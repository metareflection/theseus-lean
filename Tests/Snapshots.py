import json, os, re, sqlite3, subprocess, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake", "build", "bin", "theseus")
TS_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$")


def start_theseus(*args):
    return subprocess.Popen([BIN] + list(args), cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)


def run_theseus(*args):
    p = start_theseus(*args)
    out, err = p.communicate()
    return subprocess.CompletedProcess(p.args, p.returncode, out, err)


def read_rows(path):
    with sqlite3.connect(path) as conn:
        return conn.execute("SELECT seq, created_at, payload FROM snapshots ORDER BY seq").fetchall()


def clock(path):
    with sqlite3.connect(path) as conn:
        return conn.execute("SELECT seq FROM sqlite_sequence WHERE name = 'snapshots'").fetchone()


def contiguous(rows, n):
    return [s for s, _, _ in rows] == list(range(1, n + 1))


with tempfile.TemporaryDirectory() as tmp:
    db = os.path.join(tmp, "snapshots.db")
    ok = run_theseus("--snapshots", db)
    assert ok.returncode == 0, ok.stderr
    rows = read_rows(db)
    n = len(rows)
    assert rows and all(TS_RE.match(ts) for _, ts, _ in rows)
    assert contiguous(rows, n) and clock(db) == (n,)
    snaps = [json.loads(p) for _, _, p in rows]
    names = {s["name"] for s in snaps}

    assert any(s["event"] == "boot" and s["name"] == "alloc-greedy" and s["prevSpecExpr"] is None and s["specExpr"] == "SpecP0" and "greedyFn" in s["source"] for s in snaps)
    assert any(s["event"] == "evolve" and s["name"] == "alloc-water-fill-p2" and s["prevSpecExpr"] == "SpecP1" and s["specExpr"] == "SpecP2" for s in snaps)
    assert "alloc-hybrid" not in names and "alloc-zeros" not in names
    down = [s for s in snaps if s["name"] == "alloc-water-fill-p1-down"]
    assert len(down) == 1 and down[0]["prevSpecExpr"] == "SpecP1" and down[0]["specExpr"] == "SpecP1"

    again = run_theseus("--snapshots", db)
    assert again.returncode == 0, again.stderr
    rows2 = read_rows(db)
    assert rows2[:n] == rows and len(rows2) == 2 * n
    assert contiguous(rows2, 2 * n) and clock(db) == (2 * n,)

    conc_db = os.path.join(tmp, "concurrent.db")
    procs = [start_theseus("--snapshots", conc_db) for _ in range(2)]
    outs = [p.communicate() for p in procs]
    assert all(p.returncode == 0 for p in procs), outs
    rows3 = read_rows(conc_db)
    assert contiguous(rows3, 2 * n) and clock(conc_db) == (2 * n,)
    assert sorted(p for _, _, p in rows3) == sorted(p for _, _, p in rows2)

    with sqlite3.connect(db) as conn:
        schema = conn.execute("SELECT sql FROM sqlite_master WHERE name = 'snapshots'").fetchone()[0]

    fail_db = os.path.join(tmp, "fail.db")
    with sqlite3.connect(fail_db) as conn:
        conn.execute(schema)
        conn.execute("CREATE TRIGGER fail_swap BEFORE INSERT ON snapshots WHEN NEW.payload LIKE '%\"alloc-equal-share\"%' BEGIN SELECT RAISE(ABORT, 'injected snapshot failure'); END")
    fail = run_theseus("--snapshots", fail_db)
    assert fail.returncode != 0 and "equalShare (P0):" not in fail.stdout
    fail_rows = read_rows(fail_db)
    fail_names = {json.loads(p)["name"] for _, _, p in fail_rows}
    assert "alloc-equal-share" not in fail_names
    assert fail_rows and contiguous(fail_rows, len(fail_rows)) and clock(fail_db) == (len(fail_rows),)

    legacy_schema = schema.replace("seq INTEGER PRIMARY KEY AUTOINCREMENT, ", "")
    assert legacy_schema != schema
    legacy_db = os.path.join(tmp, "legacy.db")
    with sqlite3.connect(legacy_db) as conn:
        conn.execute(legacy_schema)
    legacy = run_theseus("--snapshots", legacy_db)
    assert legacy.returncode != 0
    with sqlite3.connect(legacy_db) as conn:
        assert conn.execute("SELECT count(*) FROM snapshots").fetchone() == (0,)

print("Snapshot regression passed.")
