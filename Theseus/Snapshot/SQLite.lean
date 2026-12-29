import Theseus.LiveGate
import SQLite.Interpolation

namespace Theseus.Snapshot

open Lean Theseus.LiveGate

def attach (live : LiveEnv) (path : String) : IO LiveEnv := do
  if path.isEmpty then throw <| IO.userError "Usage: theseus [--snapshots PATH]"
  let db ← SQLite.open path
  db.exec "PRAGMA busy_timeout = 5000"
  db.exec "CREATE TABLE IF NOT EXISTS snapshots (seq INTEGER PRIMARY KEY AUTOINCREMENT, created_at TEXT NOT NULL DEFAULT (strftime('%Y-%m-%dT%H:%M:%fZ', 'now')), payload TEXT NOT NULL)"
  return { live with
    onAccept := some fun json => do
      let payload := json.compress
      db exec! "INSERT INTO snapshots (seq, payload) VALUES (NULL, {payload})" }

end Theseus.Snapshot
