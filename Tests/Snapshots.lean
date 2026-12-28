import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import SQLite

structure Snapshot where
  event : String
  name : String
  prevSpecExpr : Option String
  specExpr : String
  source : String
  deriving Lean.FromJson

private def check (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else throw (IO.userError msg)

def main : IO Unit := do
  let bin := (← IO.appDir) / "theseus"
  let parse (s : String) : IO Snapshot := IO.ofExcept (Lean.Json.parse s >>= Lean.fromJson?)
  let theseus (db : System.FilePath) (checkExit : Bool := true) := do
    let out ← IO.Process.output { cmd := bin.toString, args := #["--snapshots", db.toString] }
    if checkExit then check (out.exitCode == 0) s!"theseus failed ({out.exitCode}): {out.stderr}"
    return out
  let fetchRows (db : System.FilePath) (existing : Array (Int64 × String × String) := #[]) := do
    let conn ← SQLite.open db.toString
    let rows ← (← conn query!"SELECT seq, created_at, payload FROM snapshots ORDER BY seq"
      as (Int64 × String × String)).toArray
    let clocks ← (← conn query!"SELECT seq FROM sqlite_sequence WHERE name = 'snapshots'" as Int64).toArray
    let badTs ← (← conn query!"SELECT COUNT(*) FROM snapshots WHERE created_at IS NULL OR strftime('%Y-%m-%dT%H:%M:%fZ', created_at) IS NOT created_at" as Int64).toArray
    check (clocks == #[Int64.ofNat rows.size]) s!"clock mismatch: {clocks} vs {rows.size}"
    check (rows.map (·.1) == (Array.range rows.size).map (fun i => Int64.ofNat (i + 1))) "non-contiguous snapshot seq"
    check (badTs == #[0]) s!"invalid snapshot timestamps: {badTs}"
    check (rows.size >= existing.size && rows.extract 0 existing.size == existing) "existing snapshot rows changed"
    return rows.extract existing.size rows.size

  IO.FS.withTempDir fun dir => do
    let baseDb := dir / "baseline.db"
    let _ ← theseus baseDb
    let baseRows ← fetchRows baseDb
    let basePayloads := baseRows.map (·.2.2)

    do
      let snaps ← basePayloads.mapM parse
      let some boot := snaps.find? fun s =>
          s.event == "boot" && s.name == "alloc-greedy" && s.prevSpecExpr.isNone && s.specExpr == "SpecP0"
        | throw (IO.userError "missing boot snapshot for alloc-greedy")
      check (boot.source.contains "greedyFn") "boot snapshot missing greedyFn source"
      check (snaps.any fun s =>
          s.event == "evolve" && s.name == "alloc-water-fill-p2" &&
          s.prevSpecExpr == some "SpecP1" && s.specExpr == "SpecP2")
        "missing evolve snapshot for alloc-water-fill-p2"
      check (!snaps.any fun s => s.name == "alloc-hybrid" || s.name == "alloc-zeros") "rejected candidates recorded"
      let down := snaps.filter (·.name == "alloc-water-fill-p1-down")
      check (down.map (fun s => (s.prevSpecExpr, s.specExpr)) == #[(some "SpecP1", "SpecP1")])
        "unexpected alloc-water-fill-p1-down snapshots"
      IO.println "PASS test_snapshot_events"

    do
      let copy := dir / "rerun.db"
      IO.FS.writeBinFile copy (← IO.FS.readBinFile baseDb)
      let _ ← theseus copy
      check ((← fetchRows copy baseRows).map (·.2.2) == basePayloads) "rerun payloads mismatch"
      IO.println "PASS test_rerun_appends"

    do
      let db := dir / "concurrent.db"
      let t1 ← IO.asTask (prio := .dedicated) (theseus db)
      let t2 ← IO.asTask (prio := .dedicated) (theseus db)
      let (r1, r2) := (← IO.wait t1, ← IO.wait t2)
      let _ ← IO.ofExcept r1
      let _ ← IO.ofExcept r2
      check (((← fetchRows db).map (·.2.2)).qsort == (basePayloads ++ basePayloads).qsort)
        "concurrent writer payloads mismatch"
      IO.println "PASS test_concurrent_writers"

    do
      let copy := dir / "fail.db"
      IO.FS.writeBinFile copy (← IO.FS.readBinFile baseDb)
      (← SQLite.open copy.toString).exec <|
        "CREATE TRIGGER fail_swap BEFORE INSERT ON snapshots " ++
        "WHEN NEW.payload LIKE '%\"alloc-equal-share\"%' " ++
        "BEGIN SELECT RAISE(ABORT, 'injected snapshot failure'); END"
      let out ← theseus copy (checkExit := false)
      check (out.exitCode != 0) "expected non-zero exit on injected failure"
      check (!out.stdout.contains "equalShare (P0):") "failed candidate was installed"
      let added := (← fetchRows copy baseRows).map (·.2.2)
      check (!added.isEmpty && added == basePayloads.extract 0 added.size)
        "post-failure rows did not match baseline prefix"
      let snaps ← added.mapM parse
      check (!snaps.any (·.name == "alloc-equal-share")) "failed snapshot alloc-equal-share was recorded"
      IO.println "PASS test_failed_swap_rolls_back"

    do
      let db := dir / "legacy.db"
      (← SQLite.open db.toString).exec "CREATE TABLE snapshots (created_at TEXT, payload TEXT)"
      let before ← IO.FS.readBinFile db
      let out ← theseus db (checkExit := false)
      check (out.exitCode != 0) "expected non-zero exit on legacy schema"
      check ((← IO.FS.readBinFile db) == before) "legacy database was modified"
      IO.println "PASS test_legacy_schema_rejected"
