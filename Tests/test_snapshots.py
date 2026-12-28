import json
import re
import shutil
import sqlite3
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
TS_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$")
ROWS_SQL = "SELECT seq, created_at, payload FROM snapshots ORDER BY seq"
CLOCK_SQL = "SELECT seq FROM sqlite_sequence WHERE name = 'snapshots'"


def theseus(db, check=True):
    cmd = [ROOT / ".lake/build/bin/theseus", "--snapshots", db]
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=check)


def fetch_rows(db, existing=()):
    with sqlite3.connect(db) as conn:
        rows = conn.execute(ROWS_SQL).fetchall()
        (clock,) = conn.execute(CLOCK_SQL).fetchone()
    assert [seq for seq, _, _ in rows] == list(range(1, clock + 1))
    assert all(TS_RE.match(ts) for _, ts, _ in rows)
    assert rows[: len(existing)] == list(existing)
    return rows[len(existing) :]


@pytest.fixture(scope="module")
def baseline(tmp_path_factory):
    db = tmp_path_factory.mktemp("baseline") / "snapshots.db"
    theseus(db)
    return db, fetch_rows(db)


def test_snapshot_events(baseline):
    snaps = [json.loads(p) for _, _, p in baseline[1]]
    meta = [(s["event"], s["name"], s["prevSpecExpr"], s["specExpr"]) for s in snaps]
    boot = meta.index(("boot", "alloc-greedy", None, "SpecP0"))
    assert "greedyFn" in snaps[boot]["source"]
    assert ("evolve", "alloc-water-fill-p2", "SpecP1", "SpecP2") in meta
    assert not {m[1] for m in meta} & {"alloc-hybrid", "alloc-zeros"}
    down = [m[2:] for m in meta if m[1] == "alloc-water-fill-p1-down"]
    assert down == [("SpecP1", "SpecP1")]


def test_rerun_appends(baseline, tmp_path):
    copy = shutil.copy(baseline[0], tmp_path)
    theseus(copy)
    new = fetch_rows(copy, existing=baseline[1])
    assert [p for _, _, p in new] == [p for _, _, p in baseline[1]]


def test_concurrent_writers(baseline, tmp_path):
    db = tmp_path / "concurrent.db"
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(theseus, [db, db]))
    expected = sorted(2 * [p for _, _, p in baseline[1]])
    assert sorted(p for _, _, p in fetch_rows(db)) == expected


def test_failed_swap_rolls_back(baseline, tmp_path):
    copy = shutil.copy(baseline[0], tmp_path)
    sqlite3.connect(copy).execute(
        "CREATE TRIGGER fail_swap BEFORE INSERT ON snapshots "
        "WHEN NEW.payload LIKE '%\"alloc-equal-share\"%' "
        "BEGIN SELECT RAISE(ABORT, 'injected snapshot failure'); END"
    )
    result = theseus(copy, check=False)
    assert result.returncode != 0
    assert "equalShare (P0):" not in result.stdout
    new = [p for _, _, p in fetch_rows(copy, existing=baseline[1])]
    assert new and new == [p for _, _, p in baseline[1][: len(new)]]
    assert "alloc-equal-share" not in {json.loads(p)["name"] for p in new}


def test_legacy_schema_rejected(tmp_path):
    db = tmp_path / "legacy.db"
    conn = sqlite3.connect(db)
    conn.execute("CREATE TABLE snapshots (created_at TEXT, payload TEXT)")
    before = list(conn.iterdump())
    assert theseus(db, check=False).returncode != 0
    assert list(conn.iterdump()) == before
