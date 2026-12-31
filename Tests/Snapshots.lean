import Theseus.LiveGate
import SQLite

open System (FilePath)
open Theseus.LiveGate (SnapshotRecord)
abbrev SnapshotRow := Int64 × String × String

private def check (ok : Bool) (msg : String) : IO Unit := if ok then pure () else throw (IO.userError msg)
private def parseSnapshot (s : String) : IO SnapshotRecord := IO.ofExcept (Lean.Json.parse s >>= Lean.fromJson?)
private def payloads (rows : Array SnapshotRow) : Array String := rows.map (·.2.2)

private def theseusArgs (db : FilePath) : IO IO.Process.SpawnArgs :=
  return { cmd := ((← IO.appDir) / "theseus").toString, args := #["--snapshots", db.toString] }

private def fetchRows (db : FilePath) (existing : Array SnapshotRow := #[]) : IO (Array SnapshotRow) := do
  let conn ← SQLite.open db.toString
  let rows ← (← conn query!"SELECT seq, created_at, json_set(payload, '$.parent', NULL) FROM snapshots ORDER BY seq" as SnapshotRow).toArray
  let clocks ← (← conn query!"SELECT seq FROM sqlite_sequence WHERE name = 'snapshots'" as Int64).toArray
  let tsOk ← (← conn query!"SELECT COUNT(*) FROM snapshots WHERE strftime('%Y-%m-%dT%H:%M:%fZ', created_at) = created_at"
    as Int64).toArray
  let badLinks ← (← conn query!"SELECT COUNT(*) FROM snapshots s
      LEFT JOIN snapshots p ON p.seq = json_extract(s.payload, '$.parent')
      WHERE (json_extract(s.payload, '$.event') = 'boot') != (p.seq IS NULL)
        OR json_extract(s.payload, '$.parent') >= s.seq
        OR json_extract(s.payload, '$.prevSpecExpr') IS NOT json_extract(p.payload, '$.specExpr')" as Int64).toArray
  check (badLinks == #[0]) "bad parent links"
  let n := Int64.ofNat rows.size
  check (clocks == #[n] && tsOk == #[n]) s!"clock/timestamp mismatch: {clocks}, {tsOk} vs {n}"
  check (rows.map (·.1) == (Array.range rows.size).map (fun i => Int64.ofNat (i + 1))) "non-contiguous seq"
  check (rows.size >= existing.size && rows.extract 0 existing.size == existing) "existing rows changed"
  return rows.extract existing.size rows.size

private def testRecordsOnlyAcceptedSnapshots (base : Array SnapshotRow) : IO Unit := do
  let snaps ← (payloads base).mapM parseSnapshot
  let key (s : SnapshotRecord) := (s.event, s.name, s.prevSpecExpr, s.specExpr)
  check (snaps.any fun s => key s == ("boot", "alloc-greedy", none, "SpecP0") && s.source.contains "greedyFn")
    "bad boot snapshot"
  check (snaps.any (key · == ("evolve", "alloc-water-fill-p2", some "SpecP1", "SpecP2"))) "missing evolve"
  check (!snaps.any fun s => s.name == "alloc-hybrid" || s.name == "alloc-zeros") "rejected recorded"
  let down := snaps.filter (·.name == "alloc-water-fill-p1-down")
  check (down.map (fun s => (s.prevSpecExpr, s.specExpr)) == #[(some "SpecP1", "SpecP1")]) "bad downgrade"

private def testRerunAppends (db : FilePath) (baseBytes : ByteArray) (base : Array SnapshotRow) : IO Unit := do
  IO.FS.writeBinFile db baseBytes
  check (payloads (← IO.Process.run (← theseusArgs db) *> fetchRows db base) == payloads base) "rerun mismatch"

private def testConcurrentWriters (db : FilePath) (base : Array SnapshotRow) : IO Unit := do
  let args ← theseusArgs db
  let tasks ← #[(), ()].mapM fun _ => IO.asTask (prio := .dedicated) (IO.Process.run args)
  for r in (← tasks.mapM (IO.wait ·)) do discard <| IO.ofExcept r
  check ((payloads (← fetchRows db)).qsort == (payloads base ++ payloads base).qsort) "concurrent mismatch"

private def testFailedWriteInstallsNothing (db : FilePath) (baseBytes : ByteArray) (base : Array SnapshotRow) : IO Unit := do
  IO.FS.writeBinFile db baseBytes
  (← SQLite.open db.toString).exec <|
    "CREATE TRIGGER fail_swap BEFORE INSERT ON snapshots WHEN NEW.payload LIKE '%\"alloc-equal-share\"%' " ++
    "BEGIN SELECT RAISE(ABORT, 'injected snapshot failure'); END"
  let out ← IO.Process.output (← theseusArgs db)
  check (out.exitCode != 0 && !out.stdout.contains "equalShare (P0):") s!"swap not rolled back (exit={out.exitCode})"
  let added := payloads (← fetchRows db base)
  check (!added.isEmpty && added == payloads (base.extract 0 added.size)) "post-failure prefix mismatch"
  check (!(← added.mapM parseSnapshot).any (·.name == "alloc-equal-share")) "failed snapshot recorded"

private def testTamperedSnapshotRejected (db : FilePath) (baseBytes : ByteArray) : IO Unit := do
  IO.FS.writeBinFile db baseBytes
  (← SQLite.open db.toString).exec <|
    "CREATE TRIGGER tamper AFTER INSERT ON snapshots WHEN NEW.payload LIKE '%\"alloc-water-fill-p1\"%' " ++
    "BEGIN UPDATE snapshots SET payload = replace(payload, 'waterFill_satisfies_p1', 'sorry') WHERE seq = NEW.seq; END"
  let out ← IO.Process.output (← theseusArgs db)
  check (out.exitCode != 0 && out.stderr.contains "axiom_audit" && !out.stdout.contains "ratchet P0->P1->P2")
    s!"tampered snapshot restored (exit={out.exitCode})"

private def testLegacySchemaRejected (db : FilePath) : IO Unit := do
  (← SQLite.open db.toString).exec "CREATE TABLE snapshots (created_at TEXT, payload TEXT)"
  let before ← IO.FS.readBinFile db
  check ((← IO.Process.output (← theseusArgs db)).exitCode != 0) "legacy schema not rejected"
  check ((← IO.FS.readBinFile db) == before) "legacy database was modified"

def main : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let baseDb := dir / "baseline.db"
    let base ← IO.Process.run (← theseusArgs baseDb) *> fetchRows baseDb
    let baseBytes ← IO.FS.readBinFile baseDb
    let run (name : String) (act : IO Unit) : IO Unit := act *> IO.println s!"PASS {name}"
    run "testRecordsOnlyAcceptedSnapshots" (testRecordsOnlyAcceptedSnapshots base)
    run "testRerunAppends" (testRerunAppends (dir / "rerun.db") baseBytes base)
    run "testConcurrentWriters" (testConcurrentWriters (dir / "concurrent.db") base)
    run "testFailedWriteInstallsNothing" (testFailedWriteInstallsNothing (dir / "fail.db") baseBytes base)
    run "testLegacySchemaRejected" (testLegacySchemaRejected (dir / "legacy.db"))
    run "testTamperedSnapshotRejected" (testTamperedSnapshotRejected (dir / "tamper.db") baseBytes)
