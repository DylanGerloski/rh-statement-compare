#!/usr/bin/env python3
"""package -- the step 3 package (Hearth #81529 item 5): one repo-ready folder from one `rh_instance.py all` run.

  python package.py build    --run OUT/rh-all-<stamp> --out PKGDIR [--pins ../pins.json]
  python package.py check    PKGDIR      # every file's sha256 against MANIFEST.json, nothing unlisted, scan clean
  python package.py selftest             # no Lean: builds a fake run, packages it, then tampers and plants

The folder (TRIAGE until his click; built and checked locally, never published from here, K9):
  tool/        kexport.lean, kcompare.py, rh_instance.py, package.py, README.md (the committed tool)
  run/         every stage's small outputs: hashes tables, diff.json/diff.txt, manifest.json, rootcheck.json,
               rh_plants.json, selftest.json, all.json (the raw .export.tsv node tables are NOT copied: each is
               re-made by the rerun; their sha256 stay in each manifest.json)
  plants/      the exact .lean source of every plant module compiled for the RH plants (from work/*_src)
  selftest_records/  the toy selftest record the verdicts cite
  pins.json    upstream URLs and commits
  MANIFEST.json  sha256 of every file above, the tool sha256, the run's stamps, the rerun commands
  RERUN.md     the commands, in order

Refusals: a run whose all.json does not list every stage, or names a STOPPED stage; a file that still holds this
machine's home path, the account name, or a private token after the home path is rewritten to `~` (the folder may
become public; the scan is the gate, and `check` runs it again).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import collections
import os
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]   # kcompare -> rh_build -> smith -> territories -> the repo
LABEL = "TRIAGE"
TOOL = ["kexport.lean", "kcompare.py", "rh_instance.py", "package.py", "README.md", "kmodules.lean", "attrib.py"]
RUN_FILES = re.compile(r"(\.hashes\.tsv|diff\.json|diff\.txt|manifest\.json|rootcheck\.json|rh_plants\.json|"
                       r"selftest\.json|all\.json|attrib\.json|\.modules\.tsv|\.names\.txt)$")
# Every stage of the plan, SHORT-B's included: the package is built once, after SHORT-B's stages (Hearth #81681 item 3).
STAGES_REQUIRED = ["long_tree", "long_iia", "long_evidence", "toy_selftest", "rh_plants_short_a", "rh_plants_short_b", "rootcheck_long", "rootcheck_short_a",
                   "rootcheck_short_b", "self_long", "compare_long_short_a", "compare_long_short_b",
                   "compare_short_b_short_a"]
TEXT_SUFFIX = {".json", ".tsv", ".txt", ".md", ".lean", ".py", ".toml", ".log", ".jsonl", ".out"}


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def path_forms(h: str) -> list[str]:
    forms = {h, h.replace("\\", "/"), h.replace("\\", "\\\\")}
    if len(h) > 2 and h[1] == ":":  # a drive-letter path also has an MSYS form, /<drive>/rest
        forms.add("/" + h[0].lower() + h[2:].replace("\\", "/"))
    return sorted(forms, key=len, reverse=True)


def home_forms() -> list[str]:
    return path_forms(str(Path.home()))


def elan_home() -> Path:
    return Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))


def hostnames() -> list[str]:
    import socket
    names = {socket.gethostname(), os.environ.get("COMPUTERNAME", "")}
    return sorted(n for n in names if n and len(n) >= 3)


# Names of this machine's folders and this repo's layout: a path the role rewrite missed refuses the build
# instead of shipping (Hearth #81662 item 1). Assembled from pieces so the shipped file does not hold them.
LAYOUT = ["terri" + "tories/", "terri" + r"tories\\", "Dev" + r"[/\\]+" + "kiln", "rh" + "_j2", "rh" + "_long"]


def forbidden() -> list[re.Pattern]:
    user = Path.home().name
    pats = [re.compile(re.escape(f), re.I) for f in home_forms()]
    if len(user) >= 3:
        pats.append(re.compile(r"(?<![A-Za-z])" + re.escape(user) + r"(?![A-Za-z])", re.I))
    for hn in hostnames():  # the machine's network name (Sage #81661 item 2), e.g. in a kept lake output tail
        pats.append(re.compile(r"(?<![A-Za-z0-9])" + re.escape(hn) + r"(?![A-Za-z0-9])", re.I))
    # Assembled from pieces, so this file (which ships in the package) does not hold the tokens it refuses.
    toks = ["kiln" + "end" + r"\d*", "@gm" + r"ail\.com", r"\b" + "j" + "ev" + r"\b", "type" + "safe", "kiln" + r"\.db"]
    pats += [re.compile(p, re.I) for p in toks + LAYOUT]
    # Any drive-letter path left is one no role caught (Sage #81672 item 2); "https://" is not one.
    pats.append(re.compile(r"(?<![A-Za-z])[A-Za-z]:[\\/](?![\\/])"))
    # ... and any MSYS root at a path start, /<drive>/ (Hearth #81676); a relative a/b/c is not one.
    pats.append(re.compile(r"(?m)(?:^|(?<=[\s\"'=(\[,]))/[A-Za-z]/"))
    return pats


# an evidence file whose source name is an internal label is packaged under a plain one (his inbox row 2086, P1)
EVIDENCE_AS = {"d_cheap20.log": "d_first20_modules.log"}


def ev_name(e) -> str:
    return EVIDENCE_AS.get(Path(e).name, Path(e).name)


def role_map(run: Path, tool_dir: Path, projects: dict[str, str], evidence: list[str] = ()) -> list[tuple[str, str]]:
    """Every absolute path a record can hold -> its role placeholder (Hearth #81662 item 1, Sage #81663):
    <RUN> the run directory, <TOOL> the tool folder, <NAME> each lake project, <ELAN> elan's home.
    Longest form first, so <RUN> under <TOOL> and a project's .lake under it map to the most specific role."""
    roles = [(run, "<RUN>"), (tool_dir, "<TOOL>"), (elan_home(), "<ELAN>")]
    roles += [(Path(d), f"<{n}>") for n, d in projects.items()]
    # (ii-a)/(ii-b)/(ii-c) files from the seat that ran them: each becomes evidence/<name> (Architect #81688)
    roles += [(Path(e), f"evidence/{ev_name(e)}") for e in evidence]
    pairs = []
    for p, ph in roles:
        for q in {str(p), str(Path(p).resolve())}:
            pairs += [(f, ph) for f in path_forms(q)]
        # the repo-relative form too (a record's "rerun" line is written from the repo root) maps to
        # the same placeholder, in both slash directions (repo-relative paths are as private as absolute ones)
        try:
            rel = Path(p).resolve().relative_to(REPO_ROOT)
            pairs += [(rel.as_posix(), ph), (str(rel).replace("/", "\\"), ph)]
        except ValueError:
            pass
    return sorted(set(pairs), key=lambda x: len(x[0]), reverse=True)


def scrub_text(s: str, pmap: list[tuple[str, str]]) -> str:
    for f, ph in pmap:
        s = re.sub(re.escape(f) + r"(?=[/\\\"'\s,;:\]\)}]|$)", lambda m: ph, s, flags=re.I)
    return s


def package_files(root: Path):
    """Every file under ROOT except a top-level .git/ (Hearth #82053: the package is its own git repo, and a clone of
    it must pass `check .`; .git holds the repository, not the package)."""
    for p in sorted(root.rglob("*")):
        if p.is_file() and p.relative_to(root).parts[0] != ".git":
            yield p


def scan(root: Path) -> list[str]:
    hits, pats = [], forbidden()
    for p in package_files(root):
        rel = p.relative_to(root).as_posix()
        for pat in pats:
            if pat.search(rel):
                hits.append(f"{rel}: path matches {pat.pattern}")
        # every file is read, whatever its suffix: a suffix the scrub does not rewrite must still refuse, never pass
        # unread (d_cheap20.log carried LEAN_PATH home paths past a suffix list, 2026-12-03)
        if True:
            txt = p.read_bytes().decode("utf-8", errors="replace")
            for pat in pats:
                m = pat.search(txt)
                if m:
                    ln = txt.count("\n", 0, m.start()) + 1
                    hits.append(f"{rel}:{ln}: matches {pat.pattern}")
    return hits


def copy_scrubbed(src: Path, dst: Path, pmap: list[tuple[str, str]]):
    dst.parent.mkdir(parents=True, exist_ok=True)
    if src.suffix in TEXT_SUFFIX:
        dst.write_text(scrub_text(src.read_text(encoding="utf-8"), pmap), encoding="utf-8", newline="\n")
    else:
        shutil.copyfile(src, dst)


def build(run: Path, out: Path, pins: Path | None, tool_dir: Path = HERE, required=STAGES_REQUIRED,
          projects: dict[str, str] | None = None, extra_evidence: list[str] | None = None,
          scrub_roles: dict[str, str] | None = None) -> dict:
    run, out = run.resolve(), out.resolve()
    allj = run / "all.json"
    if not allj.exists():
        raise SystemExit(f"REFUSED: {allj} not found; package only a finished `rh_instance.py all` run")
    summ = json.loads(allj.read_text(encoding="utf-8"))
    st = summ.get("stages", {})
    missing = [s for s in required if s not in st]
    if missing:
        raise SystemExit(f"REFUSED: all.json lacks stages {missing}: the run did not finish")
    # Present is not passed: a stopped stage is written with ok false before the chain stops (Sage #81682).
    failed = [k for k, v in st.items() if not (isinstance(v, dict) and v.get("ok") is True)]
    if failed:
        raise SystemExit(f"REFUSED: stages {failed} did not pass (ok is not true)")
    projects = {**summ.get("projects", {}), **(projects or {})}
    # Extra evidence (e.g. Forge's shortb_pin.json, Architect 11n): cited files from outside the run, packaged like
    # the run's own evidence (scrubbed, sha256 in MANIFEST).
    evidence = summ.get("evidence", []) + list(extra_evidence or [])
    names = [ev_name(e) for e in evidence]
    if len(set(names)) != len(names):
        raise SystemExit(f"REFUSED: two evidence files share a name: {names}")
    pmap = role_map(run, tool_dir, {**projects, **(scrub_roles or {})}, evidence)
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f"REFUSED: {out} is not empty")
    out.mkdir(parents=True, exist_ok=True)
    for f in TOOL:
        copy_scrubbed(tool_dir / f, out / "tool" / f, pmap)
    for p in sorted(run.rglob("*")):
        if p.is_file() and RUN_FILES.search(p.name) and "work" not in p.relative_to(run).parts:
            copy_scrubbed(p, out / "run" / p.relative_to(run), pmap)
    for p in sorted(run.rglob("*.lean")):
        parts = p.relative_to(run).parts
        if "work" in parts and any(x.endswith("_src") for x in parts):
            copy_scrubbed(p, out / "plants" / p.relative_to(run), pmap)
    for e in evidence:
        if not Path(e).exists():
            raise SystemExit(f"REFUSED: evidence file {e} is gone since the run")
        copy_scrubbed(Path(e), out / "evidence" / ev_name(e), pmap)
    recs = tool_dir / "selftest_records"
    if recs.exists():
        for p in sorted(recs.glob("*.json")):
            copy_scrubbed(p, out / "selftest_records" / p.name, pmap)
    if pins and pins.exists():
        copy_scrubbed(pins, out / "pins.json", pmap)
    le = line_endings(projects)
    pins_rec = pin_checks(list(extra_evidence or []), projects)
    if pins_rec["fails"]:
        raise SystemExit("REFUSED: a pin check fails the hand-over (Architect 11p):\n  " + "\n  ".join(pins_rec["fails"]))
    relabel(out)
    (out / "checks").mkdir(exist_ok=True)
    ck = census_kept(out)
    if ck:
        (out / "checks" / "census_kept.json").write_text(json.dumps(ck, indent=1, ensure_ascii=False), encoding="utf-8",
                                                         newline="\n")
    (out / "RERUN.md").write_text(scrub_text(rerun_text(summ, sorted(projects), le, pins_rec, projects, long_text(out)),
                                             pmap), encoding="utf-8",
                                  newline="\n")
    sc = structural(run, projects)
    mixed = {r: {g: len(v) for g, v in gs.items()} for r, gs in sc["githash_by_side"].items() if len(gs) > 1}
    if mixed:
        shutil.rmtree(out, ignore_errors=True)
        raise SystemExit("REFUSED: a side's exports carry more than one lean_githash (Sage #81689 item 2): "
                         + json.dumps(mixed))
    (out / "checks").mkdir(exist_ok=True)
    (out / "checks" / "structural.json").write_text(scrub_text(json.dumps(sc, indent=1), pmap), encoding="utf-8",
                                                     newline="\n")
    dn = d_names(list(extra_evidence or []), projects)
    if dn:
        (out / "checks" / "d_names.json").write_text(scrub_text(json.dumps(dn, indent=1), pmap), encoding="utf-8",
                                                     newline="\n")
    (out / "README.md").write_text(scrub_text(readme_text(run, summ, projects, list(extra_evidence or []), le,
                                                          pins_rec, sc, dn, long_text(out), libs_of(out)), pmap),
                                   encoding="utf-8",
                                   newline="\n")
    # a clone under core.autocrlf=true (git's Windows default) would rewrite every text file to CRLF on checkout and
    # fail every sha256 in MANIFEST.json; `* -text` keeps each file's bytes (Smith, from a clone test, 2026-12-03)
    (out / ".gitattributes").write_bytes(b"* -text" + bytes([10]))
    hits = scan(out)
    if hits:
        shutil.rmtree(out)
        raise SystemExit("REFUSED: private text survives the scrub; nothing kept:\n  " + "\n  ".join(hits[:20]))
    man = {"label": LABEL, "format": "kcompare-package-1",
           "built": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "run_started": summ.get("started"), "tool_shas_at_run": summ.get("tool_shas"),
           "tool_shas_packaged": {f: sha256_file(out / "tool" / f) for f in TOOL},
           "dropped": dropped(summ),
           "structural_holds": sc["holds"],   # false: the drift sentence reads "differs, not classed" (Architect #81801)
           "where_differences_lie": where_lie(run, sc["holds"], projects),
           "line_endings": le,
           "pin_checks": pins_rec,   # Architect AMENDMENT 11p; holds false while a short tree has no pin file   # Architect AMENDMENT 11n: the line endings each tree's sources were built from   # Architect AMENDMENT 11l (#81953)
           "stages": {k: (v.get("rc") if isinstance(v, dict) and "rc" in v else
                          {kk: vv for kk, vv in v.items() if kk in ("byte_equal", "fails", "route")}
                          if isinstance(v, dict) else v) for k, v in st.items()},
           "files": {p.relative_to(out).as_posix(): sha256_file(p) for p in sorted(out.rglob("*")) if p.is_file()}}
    (out / "MANIFEST.json").write_text(json.dumps(man, indent=1, default=str), encoding="utf-8", newline="\n")
    print(f"{LABEL} package built: {len(man['files'])} files, {out}")
    return man


PAGE_CHECK_PREFIXES = ("rootcheck_", "self_", "compare_")


def roles_of(compare_name: str, projects: dict[str, str]) -> list[str]:
    """compare_long_short_b -> ["LONG", "SHORT_B"], by the role keys of the run's projects."""
    rest = compare_name[len("compare_"):].upper()
    for r in sorted(projects, key=len, reverse=True):
        if rest.startswith(r + "_") and rest[len(r) + 1:] in projects:
            return [r, rest[len(r) + 1:]]
    return []


def where_lie(run: Path, holds: bool, projects: dict[str, str] | None = None) -> dict:
    """Architect AMENDMENT 11l (#81953): per compare, the one sentence that may be written about where its differences
    lie. Written only with structural_holds true, an attrib.json for that compare, and every attributed name in
    mathlib or core (0 PROJECT / OTHER / NOT FOUND); otherwise "differs, not classed". Revs and versions are read from
    the compare's own export H lines (manifest_rev printed from inside Lean; lean_version), never typed in."""
    out = {}
    for cd in sorted(run.glob("compare_*")):
        aj = cd / "attrib.json"
        ent = {"attrib_json": aj.exists(), "structural_holds": holds}
        def hv(side, key, pkg=None):
            for ln in (cd / f"{side}.export.tsv").read_text(encoding="utf-8").splitlines():
                f = ln.split("	")
                if f[0] == "H" and f[1] == key and (pkg is None or f[2].split(" ")[0] == pkg):
                    return f[2] if pkg is None else f[2].split("manifest_rev=")[1].split(" ")[0]
            return None
        if aj.exists():
            r = json.loads(aj.read_text(encoding="utf-8"))
            pk = sorted({k for c in r["counts"].values() for k in c})
            ent.update(counts=r["counts"], exceptions=len(r["exceptions"]), packages=pk)
            ok = holds and not r["exceptions"] and set(pk) <= {"mathlib", "core"}
        else:
            ok = False
        dj = json.loads((cd / "diff.json").read_text(encoding="utf-8")) if (cd / "diff.json").exists() else None
        if dj is None:
            ent["sentence"] = "differs, not classed"   # no diff.json: nothing to class
        elif not (dj["differing"] or dj["only_a"] or dj["only_b"]):
            # Architect AMENDMENT 11o (#81976): scope the IDENTICAL to the root's closure, and say no project module is
            # in it -- written only when both sides' root module resolves under .lake/packages/<pkg>/ (a package
            # module cannot import its consumer's modules), and the root and package are read from the H lines.
            imp = {sd: hv(sd, "import") or "" for sd in "ab"}
            pkgs = {sd: (re.search(r"[\\/]\.lake[\\/]packages[\\/]([^\\/]+)[\\/]", imp[sd]) or [None, None])[1]
                    for sd in "ab"}
            root = hv("a", "root")
            names = [Path(projects[r]).name for r in roles_of(cd.name, projects)] if projects else []
            if pkgs["a"] and pkgs["a"] == pkgs["b"] and root and len(names) == 2:
                ent["sentence"] = (f"identical as the KERNEL reads them over the closure of {pkgs['a'].capitalize()}'s "
                                   f"{root}. That closure holds no module of {names[0]} or {names[1]} by construction, "
                                   "since the statement is Mathlib's and proofs are skipped")
            else:
                ent["sentence"] = "no difference over the statement's closure, scope not classed"
        elif ok:
            ent["sentence"] = ("both sides state Mathlib's own RiemannHypothesis, so the only thing that can differ in "
                               "its closure is Mathlib and Lean core at each side's pinned versions; every difference "
                               f"found is there (Mathlib {hv('a', 'package', 'mathlib')[:10]} against "
                               f"{hv('b', 'package', 'mathlib')[:10]}, Lean core v{hv('a', 'lean_version')} against "
                               f"v{hv('b', 'lean_version')}, as recorded in "
                               f"`run/{cd.name}/manifest.json`; library pins in `pins.json`)")
        else:
            ent["sentence"] = "differs, not classed"
        out[cd.name] = ent
    return out


def export_headers(run: Path) -> dict[str, list[list[str]]]:
    """The H lines of every export table in the run (the tables themselves are not packaged: they are large and
    rebuilt by RERUN). Keyed by the export's path relative to RUN."""
    out = {}
    for p in sorted(run.rglob("*.export.tsv")):
        if "work" in p.relative_to(run).parts:
            continue
        hs = []
        with p.open(encoding="utf-8", errors="replace") as f:
            for ln in f:
                if ln.startswith("H\t"):
                    hs.append(ln.rstrip("\n").split("\t")[1:])
                elif hs:
                    break        # H lines come first; stop at the first table line
        out[p.relative_to(run).as_posix()] = hs
    return out


def _git(d: Path, *a: str) -> tuple[int, str]:
    import subprocess
    p = subprocess.run(["git", "-C", str(d), *a], capture_output=True, text=True, encoding="utf-8", errors="replace")
    return p.returncode, (p.stdout + p.stderr).strip()


def structural(run: Path, projects: dict[str, str]) -> dict:
    """Architect #81801 items 2 (RULING 11i, AMENDMENT 11j): the three structural checks that alone allow the words
    "the differences are upstream pin drift", committed in the package. Read-only: git and directory listings.
      1. every export's H search_path lines (export_headers);
      2. for every package of every side's lake-manifest.json: checked-out HEAD == manifest rev, and
         `git status --porcelain --untracked-files=no` empty;
      3. for every distinct search path an export used: each top-level module name (directory or .olean) and the
         roots that hold it; one_holder is true when every name has exactly one.
    `holds` is true only when all three hold for every side."""
    hdr = export_headers(run)
    pk = {}
    for role, d in sorted(projects.items()):
        mf = Path(d) / "lake-manifest.json"
        rows = []
        for e in (json.loads(mf.read_text(encoding="utf-8")).get("packages", []) if mf.exists() else []):
            pd = Path(d) / ".lake" / "packages" / e.get("name", "?")
            rc, head = _git(pd, "rev-parse", "HEAD")
            rc2, por = _git(pd, "status", "--porcelain", "--untracked-files=no")
            rows.append({"name": e.get("name"), "manifest_rev": e.get("rev"), "checked_out": head if rc == 0 else None,
                         "rev_equal": rc == 0 and head == e.get("rev"),
                         "porcelain_clean": rc2 == 0 and por == "", "porcelain_lines": por.splitlines()[:5]})
        pk[role] = {"manifest_present": mf.exists(), "packages": rows,
                    "all_equal_and_clean": mf.exists() and bool(rows) and all(r["rev_equal"] and r["porcelain_clean"]
                                                                                for r in rows)}
    holders = {}
    for rel, hs in hdr.items():
        roots = [v[0] for k, *v in hs if k == "search_path" and v]
        page = rel.split("/")[0].startswith(PAGE_CHECK_PREFIXES)
        key = ("page|" if page else "plant|") + "|".join(roots)   # scope in the key: no sort order decides it
        if not roots or key in holders:
            continue
        role = next((r for r, d in projects.items()
                     if any(Path(x).resolve().as_posix().startswith(Path(d).resolve().as_posix() + "/") for x in roots)), "?")
        names: dict[str, list[str]] = {}
        for r in roots:
            rp = Path(r)
            if not rp.is_dir():
                continue
            for c in rp.iterdir():
                n = c.name if c.is_dir() else c.name.split(".")[0] if c.name.endswith(".olean") else None
                if n and r not in names.setdefault(n, []):
                    names[n].append(r)
        multi = {n: rs for n, rs in names.items() if len(rs) > 1}
        # Sage #81818 item 2: (iii) is a check only for the page-check exports. A plant's overlay is a second holder of
        # Mathlib BY DESIGN while it exists, so a plant's one_holder (read after the overlay is gone) is vacuous.
        holders[key] = {"role": role, "first_export": rel, "roots": roots,
                        "scope": "page check" if page else "plant or toy selftest: overlay by design, not a check",
                        "roots_absent": [r for r in roots if not Path(r).is_dir()], "top_names": len(names),
                        "held_by_more_than_one": multi, "one_holder": not multi}
    holds = (all(v["all_equal_and_clean"] for v in pk.values()) and bool(holders)
             and any(v["scope"] == "page check" for v in holders.values())
             and all(v["one_holder"] for v in holders.values() if v["scope"] == "page check"))
    return {"label": LABEL, "rule": "read-only git and directory listings of each side, and every export's header lines",
            "export_headers": hdr, "packages": pk, "search_paths": list(holders.values()), "holds": holds,
            "githash_by_side": githash_by_side(hdr, projects)}


def githash_by_side(hdr: dict, projects: dict) -> dict:
    """Sage #81689 item 2: every export of one side carries one lean_githash, so ELAN_HOME or another lake on PATH
    cannot swap the Lean binary for one stage unseen. A side is the project whose directory holds an export's search
    path entries (shadow, run and toolchain entries set aside); an export under no project, or under two (the toy
    selftest), is not a side's and is not counted."""
    out: dict[str, dict[str, list[str]]] = {}
    for rel, hs in hdr.items():
        roots = [v[0] for k, *v in hs if k == "search_path" and v]
        gh = next((v[0] for k, *v in hs if k == "lean_githash" and v), "-")
        sides = {r for r, d in projects.items()
                 if any(Path(x).resolve().as_posix().startswith(Path(d).resolve().as_posix() + "/") for x in roots)}
        if len(sides) == 1:
            out.setdefault(sides.pop(), {}).setdefault(gh, []).append(rel)
    return out


PLAN_PROJECTS = ["LONG", "SHORT_A", "SHORT_B"]  # the plan's three sides (Hearth #81526, #81537)


def dropped(summ: dict) -> list[str]:
    """Sides of the plan this run did not include, named rather than left out silently (Sage #81679 item 2)."""
    have = summ.get("projects", {})
    return [f"{n}: not in this run; its stages are absent" for n in PLAN_PROJECTS if n not in have]


SRC_RE = re.compile(r"(\.lean|^lakefile\.(lean|toml)|^lean-toolchain|^lake-manifest\.json)$")


def lean_libs(tree: Path) -> list[dict]:
    """The [[lean_lib]] entries of a lakefile.toml: srcDir (package default, then the lib's own), roots, globs."""
    import tomllib
    lf = tree / "lakefile.toml"
    if not lf.exists():
        raise SystemExit(f"REFUSED: {lf} not found; the pin check reads lean_lib from lakefile.toml only")
    t = tomllib.loads(lf.read_text(encoding="utf-8"))
    base = t.get("srcDir", ".")
    return [{"name": l.get("name"), "srcDir": l.get("srcDir", base), "roots": l.get("roots", [l.get("name")]),
             "globs": l.get("globs", [])} for l in t.get("lean_lib", [])]


def lib_of(rel: str, tree: Path, libs: list[dict]) -> str | None:
    """The lean_lib whose roots or globs take the file at tree-relative path rel, or None."""
    if not rel.endswith(".lean"):
        return None
    f = (tree / rel).resolve()
    for l in libs:
        try:
            mod = f.relative_to((tree / l["srcDir"]).resolve()).with_suffix("").as_posix().replace("/", ".")
        except ValueError:
            continue
        for g in list(l["roots"]) + list(l["globs"]):
            if mod == g or (g.endswith(".+") and mod.startswith(g[:-2] + ".")) or \
                    (g.endswith(".*") and (mod == g[:-2] or mod.startswith(g[:-2] + "."))):
                return l["name"]
    return None


def pin_checks(evidence: list[str], projects: dict[str, str]) -> dict:
    """Architect AMENDMENT 11p (#81985): one pin file per short tree (shortb_pin.py's method). A file only in git, or
    a file that differs after CRLF->LF inside a lean_lib, fails the hand-over; every only-on-disk file is named with
    the lean_lib (or none) that takes it."""
    by_dir = {str(Path(v).resolve()).lower(): k for k, v in projects.items()}
    out, fails = {}, []
    for e in evidence:
        try:
            d = json.loads(Path(e).read_text(encoding="utf-8"))
        except (ValueError, OSError):
            continue
        if not {"rev", "unit", "only_b", "only_git", "differ_after_crlf_to_lf", "b"} <= set(d):
            continue
        role = by_dir.get(str(Path(d["b"]).resolve()).lower())
        if role is None:
            fails.append(f"pin file {Path(e).name} names a tree that is no role of the run")
            continue
        tree = Path(projects[role])
        libs = lean_libs(tree)
        only_disk = [{"file": f, "lean_lib": lib_of(f, tree, libs)} for f in d["only_b"]]
        diff_in_lib = [f for f in d["differ_after_crlf_to_lf"] if lib_of(f, tree, libs)]
        bad = ([f"{role}: only in git: {f}" for f in d["only_git"]] +
               [f"{role}: differs inside a lean_lib: {f}" for f in diff_in_lib] +
               [f"{role}: only on disk and inside lean_lib {x['lean_lib']}: {x['file']}" for x in only_disk
                if x["lean_lib"]])
        fails += bad
        out[role] = {"pin_file": Path(e).name, "rev": d["rev"], "unit": d["unit"], "n_git": d.get("n_git"),
                     "n_disk": d.get("n_disk"), "verdict_lf": d.get("verdict_lf"), "only_on_disk": only_disk,
                     "only_in_git": d["only_git"], "differ_after_crlf_to_lf": d["differ_after_crlf_to_lf"],
                     "lean_libs": libs, "holds": not bad}
    missing = sorted(r for r in projects if r.startswith("SHORT") and r not in out)
    return {"rule": "each project's git blobs at its pinned commit against its built tree", "trees": out, "missing": missing, "fails": fails,
            "holds": not fails and not missing}


def line_endings(projects: dict[str, str]) -> dict:
    """Architect AMENDMENT 11n: per built tree, the line endings its sources were built from. Every source file
    (.lean, lakefile, lean-toolchain, lake-manifest.json) outside .lake/ and .git/ is read once: crlf if it holds a
    CR LF pair, lf if it holds a LF and no CR LF, none otherwise. Read-only."""
    out = {}
    for role, d in sorted(projects.items()):
        c = collections.Counter()
        for dp, dns, fns in os.walk(Path(d)):
            dns[:] = [x for x in dns if x not in (".lake", ".git")]
            for fn in fns:
                if SRC_RE.search(fn):
                    b = (Path(dp) / fn).read_bytes()
                    c["crlf" if b"\r\n" in b else "lf" if b"\n" in b else "none"] += 1
        kind = ("CRLF" if c["crlf"] and not c["lf"] else "LF" if c["lf"] and not c["crlf"] else
                "MIXED" if c["crlf"] else "EMPTY")
        out[role] = {"built_from": kind, "files": dict(c)}
    return out


NAME_RE = re.compile(r"(?<![\w.'])([A-Z][\w']*(?:\.[\w']+)+)")


def mathlib_files_naming(proj: str, word: str) -> int | None:
    """How many .lean files under PROJ's Mathlib name WORD as a whole word (grep -rlw), or None without a Mathlib."""
    root = Path(proj) / ".lake" / "packages" / "mathlib" / "Mathlib"
    if not root.is_dir():
        return None
    pat = re.compile(r"(?<![\w'])" + re.escape(word) + r"(?![\w'])")
    return sum(1 for f in root.rglob("*.lean") if pat.search(f.read_text(encoding="utf-8", errors="replace")))


def d_names(evidence: list[str], projects: dict) -> dict | None:
    """(d)'s first failing source line, read from SHORT_A's tree: every dotted constant name on it, and for each the
    count of Mathlib files naming its last component (and, for `X.toY`, Y, the class the projection comes from) on
    LONG and on SHORT_A (Sage #82014 item 3, Hearth #82015 item 4). Text search, not elaboration: a 0 on LONG beside a
    non-zero on SHORT_A says the name has no source at LONG's pin; a 0 on both (a generated projection) says nothing."""
    d = next((json.loads(Path(e).read_text(encoding="utf-8")) for e in evidence if Path(e).name == "d_summary.json"),
             None)
    if not d or "SHORT_A" not in projects or "LONG" not in projects:
        return None
    m = re.search(r"error: (\S+?\.lean):(\d+):(\d+):", (d.get("first_error") or {}).get("line", ""))
    if not m:
        return None
    rel, ln = m.group(1), int(m.group(2))
    src = Path(projects["SHORT_A"]) / rel
    if not src.exists():
        return {"file": rel, "line": ln, "error": "not in SHORT_A's tree"}
    text = src.read_text(encoding="utf-8", errors="replace").splitlines()[ln - 1]
    rows = []
    for name in dict.fromkeys(NAME_RE.findall(text)):
        last = name.rsplit(".", 1)[1]
        words = [last] + ([last[2:]] if last.startswith("to") and last[2:3].isupper() else [])
        cnt = {w: {"LONG": mathlib_files_naming(projects["LONG"], w),
                   "SHORT_A": mathlib_files_naming(projects["SHORT_A"], w)} for w in words}
        absent = any(c["LONG"] == 0 and (c["SHORT_A"] or 0) > 0 for c in cnt.values())
        rows.append({"name": name, "files_naming": cnt, "no_source_at_long": absent})
    return {"label": LABEL, "file": rel, "line": ln, "text": text.strip(), "names": rows,
            "absent_at_long": [r["name"] for r in rows if r["no_source_at_long"]],
            "rule": "a whole-word search, grep -rlw over <PROJ>/.lake/packages/mathlib/Mathlib"}


L_11F = ("Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from "
         "strings inside an elaborator. Only building and walking the long library's whole top module would close that.")


CENSUS_KINDS = {
    "K-token": ("use", "A use of RiemannHypothesis (as a type, a conclusion or in unfold), or a declaration of a constant "
                       "with another name. No kept line declares a constant whose last component is RiemannHypothesis."),
    "K-export": ("export", "A namespace export whose name list does not contain a name equal to or ending in "
                           "RiemannHypothesis or riemannHypothesis, any case. Checked on the whole export, continuation "
                           "lines included, from evidence/long_census_exports_full.json (the census line is cut at "
                           "the first line or 240 characters)."),
    "K-ident": ("macro", "A macro whose syntax category is tactic: it fires only on its own atom in tactic position, "
                         "never on a term identifier."),
}
DECL_RH = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*"
                     r"(?:def|theorem|lemma|abbrev|structure|class|inductive|opaque|axiom|instance|example)\s+"
                     r"(?:[\w.']*\.)?RiemannHypothesis\b")


RELABEL = [
    ('"criteria_rh_compression.md AMENDMENT 11f (ii-a)(ii-c), 11g"',
     '"the head check of the long library\'s statement, with an altered-copy control"'),
    ('"AMENDMENT 11f (ii-b), 11g pre-filter"',
     '"a text search of every .lean file at the commit for the name, with a pre-filter"'),
    ('"Hearth #81804; AMENDMENT 11k (Architect #81805); Sage #81808"',
     '"rebuild of the short library on the long library\'s Lean and Mathlib, in one environment"'),
    ('"cheap20"', '"first_20_modules"'),
    ('"Architect #82124 kill line; Sage #82123"', '"each kept export read whole, continuation lines included"'),
    ('"Hearth #81959 (amends #81956); Architect #81958 item 2"',
     '"each git blob at the pinned commit against the built tree, equal up to CRLF->LF"'),
    ("Pins from Scout #80157 (git ls-remote, about 19:51Z 2026-12-01, before any file was read). LONG's tarball check is "
     "Hearth #80163 item 1; until it lands LONG is the mirror commit, 'byte identity claimed, not checked'.",
     "Pins from git ls-remote, about 19:51Z 2026-12-01, before any file was read. LONG is the mirror repository's "
     "commit; its byte identity with the original release is claimed, not checked here."),
    ("the mathlib rev in SHORT-A's lake-manifest.json (Scout #80157, Forge #80249 item 2); rh_step s2a refuses another",
     "the mathlib rev in SHORT-A's lake-manifest.json; the run refuses another"),
    (" (Sage #81609 item 2, #81616 item 2)", ""),
    (" (Architect AMENDMENT 11h)", ""),
]
RELABEL_DIRS = ["evidence", "checks", "run/selftest", "selftest_records"]


def relabel(out: Path) -> list[str]:
    """Internal record labels in the copied JSON records become plain text (stranger read S9). Tool sources are left as
    run: the rerun checks their sha256. Returns the files changed."""
    changed = []
    files = [out / "pins.json"] + [f for d in RELABEL_DIRS for f in sorted((out / d).rglob("*.json"))]
    for f in files:
        if not f.exists():
            continue
        t = f.read_text(encoding="utf-8")
        u = t
        for a, b in RELABEL:
            u = u.replace(a, b)
        if u != t:
            json.loads(u)
            f.write_text(u, encoding="utf-8", newline="")
            changed.append(f.relative_to(out).as_posix())
    return changed


def census_kept(out: Path) -> dict | None:
    """Every kept line of the long library's text search, with its kind, the reason that kind cannot change what
    RiemannHypothesis resolves to, and a mechanical check of the line against its kind. The reasons are per kind, as
    the hand reading gave them; the file does not say each line was read by hand."""
    ce = out / "evidence" / "long_census.json"
    if not ce.exists():
        return None
    c = json.loads(ce.read_text(encoding="utf-8"))
    ef = out / "evidence" / "long_census_exports_full.json"
    full = ({r["at"]: r for r in json.loads(ef.read_text(encoding="utf-8")).get("rows", [])} if ef.exists() else {})
    rows, by = [], collections.Counter()
    for r in c.get("kept_list") or []:
        kind, reason = CENSUS_KINDS.get(r.get("rule"), (None, None))
        ln = r.get("line", "")
        if kind == "use":
            ok = "RiemannHypothesis" in ln and not DECL_RH.search(ln)
        elif kind == "export":
            fr = full.get(r.get("at"))
            ok = (ln.lstrip().startswith("export") and fr is not None and not fr.get("names_riemannhypothesis")
                  and not any(n.lower().endswith("riemannhypothesis") for n in fr.get("names", [])))
        elif kind == "macro":
            ok = bool(re.search(r'\bmacro\s+"[^"]+"', ln)) and ": tactic" in ln
        else:
            ok = False
        by[kind or "unknown"] += 1
        row = {"at": r.get("at"), "line": ln, "rule": r.get("rule"), "kind": kind, "reason": reason,
               "line_agrees_with_kind": ok}
        if kind == "export":
            row["export_names_read_whole"] = len((full.get(r.get("at")) or {}).get("names", []))
        rows.append(row)
    return {"label": LABEL, "source": "evidence/long_census.json kept_list", "kept": len(rows), "by_kind": dict(by),
            "all_lines_agree": bool(rows) and all(x["line_agrees_with_kind"] for x in rows),
            "kinds": {v[0]: v[1] for v in CENSUS_KINDS.values()}, "lines": rows}


def tc_of(out: Path, gh) -> str:
    """'v4.33.1 (githash 819816b2e0; ...)': the toolchain a githash ran under, from the compare manifest that records both."""
    gh = str(gh)
    for m in sorted((out / "run").glob("compare_*/manifest.json")):
        r = json.loads(m.read_text(encoding="utf-8"))
        for side in ("a", "b"):
            x = r.get(side) or {}
            if gh in (x.get("lean_githash") or []):
                tc = (x.get("pins") or {}).get("lean_toolchain", "?").split(":")[-1]
                return (f"{tc} (githash {gh[:10]}; the pairing is side {side}'s `lean_toolchain` and `lean_githash` in "
                        f"`{m.relative_to(out).as_posix()}`)")
    return f"githash {gh[:10]} (no packaged manifest pairs it with a toolchain)"


def long_text(out: Path) -> str | None:
    """How LONG is identified, with its limit, written beside every result that uses LONG, in plain words (his inbox
    row 2086), read from the packaged evidence; None without it."""
    ia, ce = out / "evidence" / "long_iia_summary.json", out / "evidence" / "long_census.json"
    if not ia.exists():
        return None
    a = json.loads(ia.read_text(encoding="utf-8"))
    v = a.get("verdict") or {}
    t = (f"The long library's top theorem, `riemannHypothesis` (src/Main.lean:4, a line listed in "
         f"`checks/census_kept.json`), is never built, so LONG is identified by two other checks. First, the head check: "
         f"its theorem statement, elaborated under its own Lean, has Mathlib's `{a.get('head')}` constant at its head, "
         f"at commit {str(a.get('rev'))[:10]} under Lean {tc_of(out, a.get('githash'))}, and the same check on a "
         f"deliberately altered copy saw the change (`evidence/long_iia_summary.json`, the head check's summary: head "
         f"check {v.get('ii_a')}, altered copy {v.get('ii_c')}).")
    if ce.exists():
        c = json.loads(ce.read_text(encoding="utf-8"))
        t += (f" Second, a text search of all {c.get('files')} files at that commit for any other definition the name "
              f"could resolve to: {c.get('hits')} hits in {c.get('hit_files')} files, {c.get('kept')} kept after "
              f"dropping local and tactic uses (`evidence/long_census.json`).")
        ck = out / "checks" / "census_kept.json"
        if ck.exists():
            k = json.loads(ck.read_text(encoding="utf-8"))
            if k["all_lines_agree"]:
                n = k["by_kind"]
                t += (f" Each kept line is one of three kinds ({n.get('use', 0)} lines that use the name "
                      f"RiemannHypothesis, some of them declaring theorems with other names such as riemannHypothesis; "
                      f"{n.get('export', 0)} namespace exports; {n.get('macro', 0)} tactic macros). None of "
                      f"these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each "
                      f"line against its kind, are in `checks/census_kept.json`.")
    if (out / "run" / "rootcheck_long").is_dir():
        t += (" The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's "
              "`Statements` module, as an extra check: `run/rootcheck_long/`.")
    return t + " " + L_11F


# The earlier work named in the README, from public reads of Grativy6/rh_proof_redteam at 61deb690b0
# (receipt-archives/2026-11-24-lean-check-comparison.md and receipt-archives/apci-comparator) and of
# someniceguy86/public-rh-comparator-replay. Nothing in it says "first", "new", "novel" or "only".
PRIOR_RT = "https://github.com/Grativy6/rh_proof_redteam"
CMP = '[Compare.lean line 55 at Lean v4.35.0](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Check/Compare.lean#L55)'
PRIOR = {
    "earlier": (
        f"Christopher Pang's red-team ([Grativy6/rh_proof_redteam]({PRIOR_RT})) compared, in a receipt dated 24 November 2026, his own Lean "
        f"corpus with the original release of the long library; this package does not check that his copy is the "
        f"commit LONG pins. For one lemma, his copy and the original had the same claim, the same five-line proof shape and "
        f"the same three axioms (propext, Classical.choice, Quot.sound), checked by type ascription, definitional equality and `collectAxioms`, plus a "
        f"toolchain-upgrade run of his corpus ([receipt]({PRIOR_RT}/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/"
        f"2026-11-24-lean-check-comparison.md)). His experiment of 25 November 2026 in the same repository "
        f"([comparator experiment]({PRIOR_RT}/tree/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/apci-comparator)) tested whether a submission can keep a "
        f"theorem's name and visible type while changing a definition it depends on, using Lean's Comparator "
        f"(`lake comparator`) at one pin (Lean 4.36.0, one Mathlib), with `RiemannHypothesis`-shaped targets; it "
        f"checks the statement's transitive dependencies between the two exports, and found no bypass. A separate public replay "
        f"([someniceguy86/public-rh-comparator-replay](https://github.com/someniceguy86/public-rh-comparator-replay), "
        f"29 November 2026) runs `lake comparator` in one environment on grh-compact (SHORT_A) at lsernau/grh-lean commit "
        f"72fead102f, with roots `riemannHypothesis` and `riemannZeta_eq_zero_re`, under Lean v4.35.0, as its workflow "
        f"file `.github/workflows/rh-replay.yml` shows."),
    "adds": (
        f"Beyond those runs, this package walks the statement's dependencies across two pins, each library at its own Mathlib and Lean. It hashes "
        "every kernel declaration in the statement's closure (theorem proofs skipped), lists every differing "
        "declaration rather than stopping at the first mismatch, as `lake comparator` does "
        f"({CMP}), and attributes each one to the Mathlib or Lean-core version "
        "each side pins."),
}


def libs_of(out: Path) -> dict:
    """Role -> {url, commit, project} from the packaged pins.json, for naming and linking each library."""
    f = out / "pins.json"
    if not f.exists():
        return {}
    return {l["name"].replace("-", "_"): l for l in json.loads(f.read_text(encoding="utf-8")).get("libraries", [])}


def lib_link(l: dict) -> str:
    u = l["url"][:-4] if l["url"].endswith(".git") else l["url"]
    sub = "" if l.get("project", ".") == "." else "/" + l["project"]
    name = u.split("github.com/")[-1] + ("" if not sub else f", project {l['project']}")
    return f"[{name}]({u}/tree/{l['commit']}{sub}) at commit {l['commit'][:10]}"


def control_text(cd: Path, rl: list[str], libs: dict, dj: dict) -> str | None:
    """His inbox row 2088: when both sides are the same commit of the same repo, on the same Lean and Mathlib (read from
    pins.json and the compare's manifest.json), an all-identical compare is the control, and the README says so."""
    if len(rl) != 2 or any(r not in libs for r in rl) or dj.get("differing") or dj.get("only_a") or dj.get("only_b"):
        return None
    la, lb = libs[rl[0]], libs[rl[1]]
    if (la["url"], la["commit"]) != (lb["url"], lb["commit"]) or not (cd / "manifest.json").exists():
        return None
    m = json.loads((cd / "manifest.json").read_text(encoding="utf-8"))
    tc, ml = set(), set()
    for side in ("a", "b"):
        pn = (m.get(side) or {}).get("pins") or {}
        tc.add(pn.get("lean_toolchain"))
        ml.add(next((x["rev"] for x in pn.get("packages", []) if x["name"] == "mathlib"), None))
    if len(tc) != 1 or len(ml) != 1 or None in tc or None in ml:
        return None
    u = la["url"][:-4] if la["url"].endswith(".git") else la["url"]
    return (f"This line is a control, not a finding. Both short libraries are the same commit of "
            f"{u.split('github.com/')[-1]} ({la['commit'][:10]}, `pins.json`), on the same Lean "
            f"({next(iter(tc)).split(':')[-1]}) and the same Mathlib ({next(iter(ml))[:10]}) "
            f"(`run/{cd.name}/manifest.json`), so {dj['walked_a']} of {dj['walked_b']} identical is expected. It shows "
            f"the tool reports no difference where none can exist.")


def same_counts_text(run: Path, cd: Path, rl: list[str], libs: dict, dj: dict, projects: dict, seen: dict) -> str | None:
    """Architect #82191: a compare whose counts equal an earlier one's, against the same first side, where the two other
    sides are one commit on one Lean and Mathlib (pins.json and their own compare's manifest.json): say the equality
    is by construction."""
    keys = ("walked_a", "walked_b", "identical", "differing", "only_a", "only_b")
    for name, (rl0, dj0) in seen.items():
        if len(rl0) != 2 or len(rl) != 2 or rl0[0] != rl[0] or any(dj0.get(k) != dj.get(k) for k in keys):
            continue
        x, y = rl[1], rl0[1]
        if x not in libs or y not in libs or (libs[x]["url"], libs[x]["commit"]) != (libs[y]["url"], libs[y]["commit"]):
            continue
        pair = [c for c in run.glob("compare_*") if set(roles_of(c.name, projects)) == {x, y}]
        if not pair or not (pair[0] / "manifest.json").exists():
            continue
        m = json.loads((pair[0] / "manifest.json").read_text(encoding="utf-8"))
        tc, ml = set(), set()
        for side in ("a", "b"):
            pn = (m.get(side) or {}).get("pins") or {}
            tc.add(pn.get("lean_toolchain"))
            ml.add(next((q["rev"] for q in pn.get("packages", []) if q["name"] == "mathlib"), None))
        if len(tc) != 1 or len(ml) != 1 or None in tc or None in ml:
            continue
        return (f"These counts equal {' vs '.join(rl0)}'s by construction, not as a second finding: {x} and {y} are the "
                f"same commit (`pins.json`) on the same Lean and Mathlib (`run/{pair[0].name}/manifest.json`).")
    return None


def readme_text(run: Path, summ: dict, projects: dict, evidence: list[str], le: dict, pins_rec: dict, sc: dict,
                dn: dict | None = None, lt: str | None = None, libs: dict | None = None) -> str:
    """The package's front page (Hearth #82002 item 3). It leads with what has never been checked, then the test, then
    what it takes. Every number is read here from a packaged file, and that file's path is printed beside it."""
    st = summ.get("stages", {})
    wl = where_lie(run, sc["holds"], projects)
    lines = []
    seen = {}
    for cd in sorted(run.glob("compare_*")):
        if not (cd / "diff.json").exists():
            lines.append(f"- `run/{cd.name}/`: no diff.json, not read.")
            continue
        dj = {k: (len(v) if isinstance(v, list) else v)
              for k, v in json.loads((cd / "diff.json").read_text(encoding="utf-8")).items()}
        rl = roles_of(cd.name, projects)
        sen = wl[cd.name]["sentence"]
        lines.append(f"- **{' vs '.join(rl) or cd.name}** (`run/{cd.name}/diff.json`): walked {dj['walked_a']} / "
                     f"{dj['walked_b']}; identical {dj['identical']}, differing {dj['differing']}, only "
                     f"{rl[0] if rl else 'a'} {dj['only_a']}, only {rl[1] if rl else 'b'} {dj['only_b']}, missing "
                     f"{dj['missing_a']} / {dj['missing_b']}. {sen[:1].upper() + sen[1:]}"
                     + (f" (counts by package: `run/{cd.name}/attrib.json`)." if (cd / "attrib.json").exists() else "."))
        if lt and "LONG" in rl:
            lines.append("  - " + lt)
        ctl = control_text(cd, rl, libs or {}, dj)
        if ctl:
            lines.append("  - " + ctl)
        same = same_counts_text(run, cd, rl, libs or {}, dj, projects, seen)
        if same:
            lines.append("  - " + same)
        seen[cd.name] = (rl, dj)
    rc = [f"`run/{k}/`" for k, v in st.items() if k.startswith("rootcheck_short") and v.get("byte_equal")]
    plants = [k for k, v in st.items() if k.startswith("rh_plants") and v.get("ok")]
    d = None
    for e in evidence:
        if Path(e).name == "d_summary.json":
            d = json.loads(Path(e).read_text(encoding="utf-8"))
    if d:
        fe = d.get("first_error") or {}
        first_n = len(d.get("first_n") or [])
        dl = (f"It was run: `evidence/d_summary.json` reads **{d.get('status')}**. It stopped while building the first "
              f"{first_n} of {d.get('unit')}'s own modules, after {d.get('total_cpu_s')} cpu-s. The first error "
              f"(`evidence/{EVIDENCE_AS.get('d_cheap20.log')}`; `d_` in file names is the tool's label for the direct test):\n\n"
              f"    {fe.get('line', '').strip()}\n\n"
              f"{d.get('unit')} names a Mathlib constant that does not exist at the long library's Mathlib pin, so it "
              f"does not build there unedited.")
        if dn and dn.get("absent_at_long"):
            dl += (f" That error is only the first. The same line, {dn['file']}:{dn['line']}, names "
                   f"{len(dn['absent_at_long'])} constants with no source in the long library's Mathlib: "
                   f"{', '.join('`' + n + '`' for n in dn['absent_at_long'])} (`checks/d_names.json`, a text search of "
                   f"each side's Mathlib). So building {d.get('unit')} there needs at least "
                   f"those {len(dn['absent_at_long'])} names changed in its source; how many other edits it needs has not "
                   f"been measured.")
    else:
        dl = "It has not been run in this package."
    absent = (dn or {}).get("absent_at_long") or []
    if d:
        fe_name = re.search(r"`([^`]+)`", (d.get("first_error") or {}).get("line", "") or "")
        fe_short = fe_name.group(1).split(".")[-1] if fe_name else None
        others = [n.split(".")[-1] for n in absent if n.split(".")[-1] != fe_short]
        why = (f"the direct test (rebuilding {d.get('unit')}, SHORT_A, on the long library's Lean and Mathlib) stopped "
               f"while building its first {len(d.get('first_n') or [])} modules"
               + (f"; its first error is `{fe_short}`" if fe_short else "")
               + (f", one of {len(absent)} names on that line (with {', '.join('`' + n + '`' for n in others)}) that have "
                  f"no source in the long library's Mathlib." if fe_short and absent and others else "."))
    else:
        why = "the direct test (rebuilding the short library on the long one's Lean and Mathlib) has not been run."
    lb = libs or {}
    named = "; ".join(f"{r} is {lib_link(lb[r])}" for r in ("LONG", "SHORT_A", "SHORT_B") if r in lb)
    return f"""# Do the two short RH libraries in grh-lean state the same theorem as the long one? (TRIAGE)

**Both short libraries, grh-compact (SHORT_A) and grh (SHORT_B), state exactly Mathlib's `RiemannHypothesis` at their own pinned versions (identical as the
kernel reads it, over that statement's closure). Whether that statement means the same across the two Mathlib
versions is unresolved: {why}**

The libraries, as pinned in `pins.json`: {named}. Every file here names them by those roles.

The long library's statement has Mathlib's `RiemannHypothesis` constant at its head. Nothing here checks a proof, and
nothing here proves the Riemann Hypothesis. Each number below is read from the file named beside it. `MANIFEST.json`
has every file's sha256, and `RERUN.md` shows how to reproduce them. TRIAGE, on every file, means these results have
not yet been reproduced by an independent rerun. The tool sources in `tool/` keep the internal labels of the team that
wrote them (record numbers in comments and help text); they are left as run, because the rerun checks their sha256.

## Earlier work
{PRIOR['earlier']}

{PRIOR['adds']}

## The test
`tool/kcompare.py` exports every kernel declaration in a theorem's closure from each project, using that project's own
Lean and Mathlib. It hashes each declaration's type and value, but not the proofs of theorems, and compares the
hashes by name. `tool/README.md` defines the hash. Planted changes check that the walker catches what it should:
{", ".join(f"`run/{k[len('rh_'):]}/`" for k in plants) or "none"} all caught, and the toy selftest is
`run/selftest/`. "The statement's closure" below means every kernel declaration reachable from Mathlib's
`RiemannHypothesis`, under the Mathlib module that declares it: types, and the values of definitions, never proofs.
For each short library, the walk from its own top theorem gives a table byte-equal to the walk from Mathlib's
`RiemannHypothesis`
({", ".join(rc) or "none"}).

## What it found
{chr(10).join(lines)}

Every package of every side sits at its lake-manifest commit with a clean tree, and each search path has one holder
for each top-level name (`checks/structural.json`, holds: {sc["holds"]}).

The two sides use different Lean and Mathlib versions. So "differs" above means the Mathlib and Lean core that each
library is pinned to, not anything the libraries themselves define.

## What it takes
The direct test is to rebuild the short library on the long library's exact Lean and Mathlib pins, then compare in one
environment. {dl}

Two routes are left, and neither has been run. Each one tests a different library from the one asked about:
- edit the short library until it builds on the long library's Mathlib; or
- move the long library to the short library's Mathlib.

Either one ends with a single compare of the two top theorems, under one toolchain.

## Limits
- Proofs are not compared; theorem values are skipped by design.
- Every compare walks the statement's closure, which by construction holds no module of either library. The compares
  test what each library's pinned Mathlib and Lean make that statement, not the libraries' own code.
- The short trees were built from CRLF sources (`MANIFEST.json` `line_endings`; `RERUN.md` step 1).
- Pin checks: {"; ".join(f"{r}: {t['n_git'] - len(t['differ_after_crlf_to_lf']) - len(t['only_in_git'])} of {t['n_git']} "
                          f"files at {t['rev'][:10]}:{t['unit']} equal up to CRLF->LF, "
                          f"{len(t['only_on_disk'])} only on disk and in no lean_lib (`evidence/{t['pin_file']}`)"
                          for r, t in sorted(pins_rec.get("trees", {}).items())) or "none"}{
                          "; missing: " + ", ".join(pins_rec["missing"]) if pins_rec.get("missing") else ""}.
- Everything here is TRIAGE until an independent rerun.
"""


def rerun_text(summ: dict, projects: list[str], le: dict | None = None, pins_rec: dict | None = None,
               proj_dirs: dict | None = None, lt: str | None = None) -> str:
    pin_lines = []
    for role, t in sorted(((pins_rec or {}).get("trees") or {}).items()):
        eq = t["n_git"] - len(t["differ_after_crlf_to_lf"]) - len(t["only_in_git"])
        pin_lines.append(f"   - `<{role}>` against {t['rev'][:10]}:{t['unit']}: {eq} of {t['n_git']} files in git equal up to "
                         f"CRLF->LF, {len(t['differ_after_crlf_to_lf'])} differ, {len(t['only_in_git'])} only in git, "
                         f"{len(t['only_on_disk'])} only on disk (`evidence/{t['pin_file']}`).")
        for x in t["only_on_disk"]:
            pin_lines.append(f"     Only on disk: `{x['file']}`, in no lean_lib (each lib: name, srcDir, roots and globs: " +
                             "; ".join(f"{l['name']} srcDir {l['srcDir']} {l['roots'] + l['globs']}"
                                       for l in t["lean_libs"]) + "), so no olean comes from it (`evidence/" + t['pin_file'] + "`).")
    for role in (pins_rec or {}).get("missing", []):
        pin_lines.append(f"   - `<{role}>`: NO PIN FILE. Its commit rests on the build record alone.")
    pin_text = ("\n   Pin checks:\n" + "\n".join(pin_lines)) if pin_lines else ""
    roles = "\n".join(f"- `<{n}>`: the {n} lake project, cloned at its commit in `pins.json`, then built or fetched "
                      + ("(`lake exe cache get`, then `lake build Statements`; its top module `Main` is never built)."
                         if n == "LONG" else
                         "(`lake exe cache get`, then `lake build` of the modules its roots import).") for n in projects)
    tcs = summ.get("toolchains", {})
    own = []
    for n in projects:
        f = Path((proj_dirs or {}).get(n, "")) / "lean-toolchain"
        own.append(f"{n} {f.read_text(encoding='utf-8').strip()}" if (proj_dirs or {}).get(n) and f.exists() else f"{n} -")
    own_tc = ", ".join(own)
    long_l = ("\n\n" + lt) if lt else ""
    return f"""# Rerun (TRIAGE)

Every pin is in `pins.json`. Every file's sha256 is in `MANIFEST.json`. `python <TOOL>/package.py check .` re-checks them.
Paths in every record are written as role placeholders. Each one must point at:
{roles}
- `<TOOL>`: this package's `tool/` folder.
- `<RUN>`: an empty directory for the rerun's outputs.
- `<ELAN>`: elan's home. elan must provide the toolchain each project names in its `lean-toolchain`
  ({own_tc}; each read from that project's `lean-toolchain`, and recorded per compare in `run/compare_*/manifest.json`).
  A toolchain is identified by its name and the Lean githash that each export prints, never by its path.
  `--tc-a`/`--tc-b` below are not those: they name the toy selftest's two toolchains (here
  {json.dumps(tcs) if tcs else "the two named in the run's selftest record"}, from `run/all.json`).{long_l}

1. Set up each project above. LONG builds `Statements` only; its top module `Main` is never built.
   By default, clone with `git -c core.autocrlf=false clone ...` so the sources are the commit's own bytes (LF).
   The packaged run's short libraries were checked out with CRLF line endings instead. Each project's own files' line
   endings are in `MANIFEST.json`
   `line_endings` ({", ".join(f"{k} {v['built_from']}" for k, v in sorted((le or {}).items()))}). LONG's own files are LF, so no CRLF
   conversion applied to them. To reproduce the packaged run's bytes exactly, clone the short libraries with
   core.autocrlf=true; the default above is for a rerun that wants the commit's own bytes. CR changes a kernel term only inside a
   multi-line string literal (Lean 4 behaviour, not tested here). The closure of Mathlib's `RiemannHypothesis` is drawn from Mathlib, the packages Mathlib depends on, and
   Lean core. If every package's oleans come from `lake exe cache get` and core comes with elan's toolchain, no verdict on
   that closure depends on any source's line endings. How the oleans came in the packaged run is not recorded in this
   package, so that conclusion holds only on this condition. `line_endings` in MANIFEST.json counts each
   project's own files, not .lake/packages.
   Pin checks of a CRLF tree read "equal to the commit's blobs up to CRLF->LF", never byte-equal.{pin_text}
2. Run everything, in order. Each stage stops the chain on failure:

       python <TOOL>/rh_instance.py all --long <LONG> --short-a <SHORT_A> --short-b <SHORT_B> \\
           --tc-a <toolchain A> --tc-b <toolchain B> \\
           --long-iia evidence/long_iia_summary.json \\
           --long-evidence evidence/long_census.json --long-evidence evidence/long_census_plants.json \\
           --out <RUN>

   `--long-iia` is required: it is the head check's summary for LONG (described above), and without it the chain
   stops with LONG not established. `--long-evidence` carries the text-search records into the run with their
   sha256: `long_census.json` is the search itself, and `long_census_plants.json` is its control, the same search
   run with two planted lines it had to keep (an export and a macro_rules line; both are in that file, and both were kept). Both paths are relative to this package's root, so run the command from there.

3. Compare your `*.hashes.tsv` with `run/`. Each one is a sorted `name kind sha256` table over the closure.
   Equal tables mean equal kernel declarations under the hash defined in `tool/README.md`.

{chr(10).join('DROPPED ' + d for d in dropped(summ)) + chr(10) + chr(10) if dropped(summ) else ''}The packaged run started {summ.get('started')} (`run/all.json` `started`). Its tool sha256 were {json.dumps(summ.get('tool_shas'))}.
"""


def check(pkg: Path) -> int:
    pkg = pkg.resolve()
    man = json.loads((pkg / "MANIFEST.json").read_text(encoding="utf-8"))
    files = man["files"]
    bad = []
    on_disk = {p.relative_to(pkg).as_posix() for p in package_files(pkg)} - {"MANIFEST.json"}
    for rel in sorted(set(files) | on_disk):
        if rel not in files:
            bad.append(f"unlisted file {rel}")
        elif rel not in on_disk:
            bad.append(f"listed file missing {rel}")
        elif sha256_file(pkg / rel) != files[rel]:
            bad.append(f"sha256 differs {rel}")
    bad += scan(pkg)
    print(f"{LABEL} package check {'PASS' if not bad else 'FAIL'}: {len(files)} files" +
          ("" if not bad else "\n  " + "\n  ".join(bad[:30])))
    return 0 if not bad else 6


def selftest() -> int:
    ok = []

    def t(name, cond):
        ok.append(bool(cond))
        print(("PASS " if cond else "FAIL ") + name)

    tmp = Path(tempfile.mkdtemp(prefix="pkgtest_", dir=str(HERE)))
    try:
        run = tmp / "run"
        cmp_ = run / "compare_long_short_a"
        cmp_.mkdir(parents=True)
        (run / "plants_short_a" / "work" / "shadow_a_src" / "Mathlib").mkdir(parents=True)
        # Fake project dirs: role names here, none of the layout tokens the scan refuses.
        pa, pb = tmp / "projA", tmp / "projB"
        pa.mkdir()
        pb.mkdir()
        elan = elan_home() / "toolchains" / "leanprover--lean4---v4.35.0"
        stages = {s: {"rc": 0, "ok": True} for s in STAGES_REQUIRED}
        evd = tmp / "seatout"
        evd.mkdir()
        (evd / "iia.json").write_text(json.dumps({"head": "RiemannHypothesis", "error": None}), encoding="utf-8")
        stages["long_iia"]["file"] = str(evd / "iia.json")
        (run / "all.json").write_text(json.dumps({"started": "T0", "tool_shas": {}, "stages": stages,
                                                  "projects": {"SHORT_A": str(pa), "LONG": str(pb)},
                                                  "toolchains": {"a": "v4.35.0", "b": "v4.33.1"},
                                                  "evidence": [str(evd / "iia.json")]}),
                                      encoding="utf-8")
        (cmp_ / "manifest.json").write_text(json.dumps({
            "dir": str(pa), "dir2": str(pb).replace("\\", "/") + "/.lake/build",
            "tc": str(elan), "out": str(cmp_ / "a.export.tsv")}), encoding="utf-8")
        (cmp_ / "a.hashes.tsv").write_text("X\tdefn\t00\n", encoding="utf-8")
        (cmp_ / "a.export.tsv").write_text("big\n", encoding="utf-8")
        (run / "plants_short_a" / "work" / "shadow_a_src" / "Mathlib" / "RZ.lean").write_text("-- plant\n", encoding="utf-8")
        tool = tmp / "tool"
        tool.mkdir()
        for f in TOOL:
            (tool / f).write_text(f"# {f}\n", encoding="utf-8")
        pkg = tmp / "pkg"
        build(run, pkg, None, tool_dir=tool)
        m = json.loads((pkg / "run" / "compare_long_short_a" / "manifest.json").read_text(encoding="utf-8"))
        t("project, run and elan paths become role placeholders",
          m["dir"] == "<SHORT_A>" and m["dir2"] == "<LONG>/.lake/build"
          and m["tc"].startswith("<ELAN>") and m["out"].startswith("<RUN>"))
        t("no home path survives", str(Path.home()) not in json.dumps(m) and
          str(Path.home()).replace("\\", "/") not in json.dumps(m))
        rr = (pkg / "RERUN.md").read_text(encoding="utf-8")
        man = json.loads((pkg / "MANIFEST.json").read_text(encoding="utf-8"))
        t("an absent side is named as dropped in MANIFEST and RERUN", any(d.startswith("SHORT_B") for d in man["dropped"])
          and "DROPPED SHORT_B" in rr)
        t("RERUN.md names each placeholder's target", all(x in rr for x in ("`<LONG>`", "`<SHORT_A>`", "`<TOOL>`",
                                                                          "`<RUN>`", "`<ELAN>`")))
        t("raw export tables not copied", not (pkg / "run" / "compare_long_short_a" / "a.export.tsv").exists())
        aj = (pkg / "run" / "all.json").read_text(encoding="utf-8")
        t("evidence copied, its path written as evidence/<name>", (pkg / "evidence" / "iia.json").exists()
          and '"evidence/iia.json"' in aj and str(evd) not in aj)
        t(".gitattributes keeps every file's bytes in a clone, and is listed",
          (pkg / ".gitattributes").read_bytes() == b"* -text" + bytes([10]) and ".gitattributes" in man["files"])
        t("plant source copied", (pkg / "plants" / "plants_short_a" / "work" / "shadow_a_src" / "Mathlib" / "RZ.lean").exists())
        t("check passes on the fresh package", check(pkg) == 0)
        (pkg / ".git" / "objects").mkdir(parents=True)
        (pkg / ".git" / "objects" / "x").write_text("repo object\n", encoding="utf-8")
        (pkg / ".gitx").write_text("not the repo\n", encoding="utf-8")
        t("a top-level .git/ is not the package; any other unlisted file still fails",
          check(pkg) != 0 and (pkg / ".gitx").unlink() is None and check(pkg) == 0)
        shutil.rmtree(pkg / ".git")
        (pkg / "run" / "compare_long_short_a" / "a.hashes.tsv").write_text("X\tdefn\t01\n", encoding="utf-8")
        t("check fails on a tampered file", check(pkg) != 0)

        def refuses(name, text):
            (cmp_ / "diff.txt").write_text(text, encoding="utf-8")
            dst = tmp / "pkgR"
            try:
                build(run, dst, None, tool_dir=tool)
                t(name, False)
            except SystemExit as e:
                t(name, "REFUSED" in str(e) and not dst.exists())
            (cmp_ / "diff.txt").unlink()

        refuses("a private token refuses the build", "note: " + "J" + "ev latency\n")
        refuses("a home path outside every role refuses", "cache at " + str(Path.home() / "elsewhere") + "\n")
        refuses("a drive-letter path under no role refuses", "tool at " + "C:" + "\\Windows\\x.exe\n")
        refuses("an MSYS-root path under no role refuses", "tool at " + "/c" + "/Windows/x.exe\n")
        rel_dir = tmp / "reltest"
        rel_dir.mkdir()
        (rel_dir / "diff.txt").write_text("path .lake/b/c and a/b/c stay; https://x/y\n", encoding="utf-8")
        t("a relative path with one-letter parts passes the scan", not scan(rel_dir))
        (rel_dir / "x.unknownsuffix").write_text("cache at " + str(Path.home() / "elsewhere") + "\n", encoding="utf-8")
        t("the scan reads a file of any suffix", bool(scan(rel_dir)))
        pa, pb = tmp / "projA", tmp / "projB"
        sp = lambda d: ["search_path", str(d / ".lake" / "build" / "lib" / "lean")]   # noqa: E731
        gbs = githash_by_side({"x/a.export.tsv": [["lean_githash", "g1"], sp(pa)],
                               "y/a.export.tsv": [["lean_githash", "g2"], sp(pa)],
                               "x/b.export.tsv": [["lean_githash", "g1"], sp(pb)],
                               "selftest/t.export.tsv": [["lean_githash", "g3"], sp(pa), sp(pb)]},
                              {"A": str(pa), "B": str(pb)})
        t("githash by side: a swapped binary on one side shows as two githashes, the two-project selftest is no side's",
          sorted(gbs["A"]) == ["g1", "g2"] and list(gbs["B"]) == ["g1"] and "g3" not in str(gbs))
        (rel_dir / "x.unknownsuffix").unlink()
        copy_scrubbed_src = rel_dir / "b.log"
        copy_scrubbed_src.write_text("LEAN_PATH=" + str(tool) + "\\x\n", encoding="utf-8")
        copy_scrubbed(copy_scrubbed_src, rel_dir / "out" / "b.log", [(str(tool), "<TOOL>")])
        t("a .log is scrubbed on copy", "<TOOL>" in (rel_dir / "out" / "b.log").read_text(encoding="utf-8"))
        shutil.rmtree(rel_dir / "out")
        copy_scrubbed_src.unlink()
        refuses("a layout name the rewrite missed refuses", "from " + "rh" + "_long" + "/Statements\n")
        hn = hostnames()
        if hn:
            refuses("the machine's network name refuses the build", f"lake: built on {hn[0]}\n")
        good = json.loads((run / "all.json").read_text(encoding="utf-8"))
        bad = json.loads(json.dumps(good))
        bad["projects"]["SHORT_B"] = str(pa)
        del bad["stages"]["compare_short_b_short_a"]
        (run / "all.json").write_text(json.dumps(bad), encoding="utf-8")
        try:
            build(run, tmp / "pkg5", None, tool_dir=tool)
            t("a listed SHORT_B with its last stage missing refuses", False)
        except SystemExit as e:
            t("a listed SHORT_B with its last stage missing refuses", "compare_short_b_short_a" in str(e))
        bad = json.loads(json.dumps(good))
        bad["stages"]["compare_long_short_b"]["ok"] = False
        (run / "all.json").write_text(json.dumps(bad), encoding="utf-8")
        try:
            build(run, tmp / "pkg6", None, tool_dir=tool)
            t("a stage written with ok false refuses", False)
        except SystemExit as e:
            t("a stage written with ok false refuses", "did not pass" in str(e))
        (run / "all.json").write_text(json.dumps({"stages": {"toy_selftest": {"rc": 0, "ok": True}}}), encoding="utf-8")
        try:
            build(run, tmp / "pkg3", None, tool_dir=tool)
            t("an unfinished run refuses", False)
        except SystemExit as e:
            t("an unfinished run refuses", "lacks stages" in str(e))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"{LABEL} package selftest {sum(ok)}/{len(ok)}")
    return 0 if all(ok) else 5


def main(argv=None) -> int:
    for st in (sys.stdout, sys.stderr):
        st.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    b = sp.add_parser("build")
    b.add_argument("--run", required=True)
    b.add_argument("--out", required=True)
    b.add_argument("--pins", default=str(HERE.parent / "pins.json"))
    b.add_argument("--evidence", action="append", default=[], help="an extra cited file, e.g. a pin compare (11n)")
    b.add_argument("--role", action="append", default=[], metavar="NAME=PATH",
                   help="a path written as <NAME> in every packaged file; scrub only, not a project of the run")
    c = sp.add_parser("check")
    c.add_argument("pkg")
    sp.add_parser("selftest")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(Path(a.run), Path(a.out), Path(a.pins), extra_evidence=a.evidence,
              scrub_roles=dict(r.split("=", 1) for r in a.role))
        return 0
    if a.cmd == "check":
        return check(Path(a.pkg))
    return selftest()


if __name__ == "__main__":
    sys.exit(main())
