"""attrib.py -- every name in a compare's differing / only-a / only-b lists, attributed to the package that declares
it on each side (Hearth #81797 item 2). TRIAGE.

  python attrib.py COMPARE_DIR --a-dir PROJ_A --b-dir PROJ_B [--import MOD]

Reads COMPARE_DIR/diff.json. Runs kmodules.lean once per side (lake env lean --run, cwd = that side's project),
over the names that side holds (differing + only_<side>). Each olean path is mapped to its package by the
`.lake/packages/<pkg>/` segment, the toolchain's own lib (Lean core: `core`), or the project's own build
(`PROJECT`, the exception the read looks for). Writes COMPARE_DIR/attrib.json and prints the counts.
A separate tool from kexport/kcompare/rh_instance: it changes no sha that rh_instance --resume pins.
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kcompare as K  # noqa: E402

LABEL = "TRIAGE"
KMOD = HERE / "kmodules.lean"
PKG_RE = re.compile(r"[\\/]\.lake[\\/]packages[\\/]([^\\/]+)[\\/]", re.I)


def package_of(path: str, proj: Path) -> str:
    if path == "-":
        return "NOT FOUND"
    m = PKG_RE.search(path)
    if m:
        return m.group(1)
    p = Path(path).resolve()
    try:
        p.relative_to(proj.resolve())
        return "PROJECT"
    except ValueError:
        pass
    return "core" if "toolchains" in p.parts else "OTHER"


def side(proj: Path, names: list[str], imp: str, work: Path, tag: str) -> dict:
    nf, of = work / f"{tag}.names.txt", work / f"{tag}.modules.tsv"
    nf.write_text("\n".join(names) + "\n", encoding="utf-8")
    cmd = [K.which_lake(), "env", "lean", "--run", str(KMOD), "--names", str(nf), "--out", str(of), "--import", imp]
    t0 = time.time()
    p = subprocess.run(cmd, cwd=str(proj), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if p.returncode != 0 or not of.exists():
        raise SystemExit("REFUSED: kmodules failed\n" + json.dumps({"cmd": cmd, "rc": p.returncode,
                                                                     "tail": (p.stdout + p.stderr)[-3000:]}, indent=1))
    rows, hdr = {}, []
    for ln in of.read_text(encoding="utf-8").splitlines():
        f = ln.split("\t")
        if f[0] == "H":
            hdr.append(f[1:])
        elif len(f) == 3:
            rows[f[0]] = {"module": f[1], "olean": f[2], "package": package_of(f[2], proj)}
    return {"seconds": round(time.time() - t0, 1), "header": hdr, "rows": rows, "out_sha256": K.sha256_file(of)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("compare_dir")
    ap.add_argument("--a-dir", required=True)
    ap.add_argument("--b-dir", required=True)
    ap.add_argument("--import", dest="imp", default="Mathlib.NumberTheory.LSeries.RiemannZeta")
    x = ap.parse_args()
    cd = Path(x.compare_dir).resolve()
    d = json.loads((cd / "diff.json").read_text(encoding="utf-8"))
    work = cd / "attrib"
    work.mkdir(exist_ok=True)
    lists = {"differing": d["differing"], "only_a": d["only_a"], "only_b": d["only_b"]}
    ra = side(Path(x.a_dir), sorted(set(d["differing"]) | set(d["only_a"])), x.imp, work, "a")
    rb = side(Path(x.b_dir), sorted(set(d["differing"]) | set(d["only_b"])), x.imp, work, "b")
    counts, exceptions = {}, []
    for lname, names in lists.items():
        sides = [("a", ra)] if lname == "only_a" else [("b", rb)] if lname == "only_b" else [("a", ra), ("b", rb)]
        for s, r in sides:
            c = collections.Counter(r["rows"].get(n, {"package": "NOT FOUND"})["package"] for n in names)
            counts[f"{lname}@{s}"] = dict(c.most_common())
            exceptions += [{"list": lname, "side": s, "name": n, **r["rows"].get(n, {"package": "NOT FOUND"})}
                           for n in names if r["rows"].get(n, {}).get("package") in (None, "PROJECT", "OTHER", "NOT FOUND")]
    rec = {"label": LABEL, "compare_dir": str(cd), "diff_sha256": K.sha256_file(cd / "diff.json"),
           "tool_shas": {"kmodules.lean": K.sha256_file(KMOD), "attrib.py": K.sha256_file(Path(__file__))},
           "counts": counts, "exceptions": exceptions,
           "sides": {"a": {k: v for k, v in ra.items() if k != "rows"}, "b": {k: v for k, v in rb.items() if k != "rows"}}}
    (cd / "attrib.json").write_text(json.dumps(rec, indent=1), encoding="utf-8")
    for k, v in counts.items():
        print(f"{LABEL} {k}: {v}")
    print(f"{LABEL} exceptions (PROJECT / OTHER / NOT FOUND): {len(exceptions)}")
    for e in exceptions[:20]:
        print("  ", e)
    return 0


if __name__ == "__main__":
    sys.exit(main())
