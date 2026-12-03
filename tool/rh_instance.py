#!/usr/bin/env python3
"""rh_instance -- the first real instance of kcompare: RiemannHypothesis, LONG against SHORT-A / SHORT-B (TRIAGE).

  python rh_instance.py plants    --short DIR [--top-import Main] [--top-decl riemannHypothesis] [--out DIR]
  python rh_instance.py rootcheck --dir DIR   [--top-import Main] [--out DIR]
  python rh_instance.py all       --long DIR --short-a DIR [--short-b DIR] --tc-a TC --tc-b TC [--out DIR]

Plants on the RH pair (Hearth #81526, #81529, #81537; Architect AMENDMENTs 11, 11b, 11d; Sage #81527, #81533):
nothing is rebuilt in the SHORT tree. Each plant is ONE module compiled with the SHORT project's own
toolchain (`lake env lean -R SRC -o SHADOW/... SRC/...`, cwd = the SHORT project) into its own shadow
directory, which the export puts FIRST on the search path (`kexport --shadow`). Every other .olean is the
project's own, unchanged. The export is the same kexport binary and flags as the real compare.

  root R0 = --import Mathlib.NumberTheory.LSeries.RiemannZeta --root RiemannHypothesis
  z0  control: RiemannZeta.lean recompiled unchanged into a shadow; diff against the real R0 must be EMPTY
      (shows the shadow route adds nothing of its own), and plant (a) below shows the shadow is read.
  a   RiemannZeta.lean with RiemannHypothesis's `s.re = 1 / 2` made `s.re = 2 / 1`: differing == {RiemannHypothesis}
  c   RiemannZeta.lean with `riemannZeta` renamed `riemannZetaK` throughout the file:
      only_a has riemannZeta, only_b has riemannZetaK, differing has RiemannHypothesis
  KPlant module (imports RiemannZeta; root KPlant.wrap := RiemannHypothesis ∧ <paths>), base k0 and:
  b   KPlant.out (never reached) 0 -> 1: diff EMPTY, KPlant.out walked on neither side
  d   a new KPlant.hidden reached only through the instance KPlant.instC: only_b has it, instC differs,
      KPlant.wrap does not differ
  e   a new KPlant.viaImplicit reached only through an implicit argument: only_b has it, wrap differs
  g   KPlant.S's field `a : ℕ` made `a : ℤ`: differing has KPlant.S.mk
  f   self: two separate exports of R0 on the real SHORT: 0 differing, 0 one-sided, equal walk counts
  The KPlant walk must contain the whole R0 closure (it crosses the real RH closure); checked by name.

rootcheck (Hearth #81537 item 2, Architect 11d item 2): on an unplanted project, the hash table of
RiemannHypothesis's closure under R0 must equal, byte for byte, the table under the top-module root
(`--import <top> --root RiemannHypothesis`), with both walk counts. A mismatch voids the cheap root.
It also prints the top decl's type head from inside Lean (cheap-route precondition, Sage #81527 item 4).
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kcompare as K  # noqa: E402

LONG_REV = "40e56bab026552e089d7afcfeff08d2defb9c005"  # LONG's pin (pins.json, Architect #81699)
# sha256 of src/Statements.lean at LONG_REV (git show, raw bytes), 783 bytes (Sage #81703 item 3)
LONG_STATEMENTS_SHA = "79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf"
# LONG's lake files at LONG_REV (git show, raw bytes); lake reads them, so long_tree checks them itself (Forge #81726)
LONG_LAKE_FILES = {"lake-manifest.json": "fee57ee9ed399d0a638ca955e5ad40a37a36eeb9b6dfd9f5964114fa7bbe4774",
                   "lean-toolchain": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71",
                   "lakefile.toml": "b831ad8cac0babb7bf713433259bdfe5163e58c90734e86d71536d4e30ddec4c"}
IIA_LOGS = ["iia_head_base.log", "iia_head_restored.log"]
RZ_MOD = "Mathlib.NumberTheory.LSeries.RiemannZeta"
RZ_REL = Path("Mathlib/NumberTheory/LSeries/RiemannZeta")
RH = "RiemannHypothesis"
RH_LINE = "  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2"
# Mathlib's own leanOptions (its lakefile.lean, mathlibLeanOptions), which `lake build` would pass.
MATHLIB_D = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]

KPLANT = """import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace KPlant

class C where
  k : ℕ

instance instC : C := ⟨0⟩

def out : ℕ := 0

structure S where
  a : ℕ

def g {k : ℕ} : Prop := k = k

def wrap : Prop := RiemannHypothesis ∧ C.k = C.k ∧ (∀ t : S, t = t) ∧ g (k := 0)

end KPlant
"""

KPLANTS = {
    "b": {"what": "KPlant.out, outside the closure, 0 -> 1",
          "edits": [("def out : ℕ := 0", "def out : ℕ := 1")],
          "expect": {"differing_eq": [], "only_a_eq": [], "only_b_eq": [], "absent": ["KPlant.out"]}},
    "d": {"what": "new KPlant.hidden reached only through the instance KPlant.instC",
          "edits": [("instance instC : C := ⟨0⟩", "def hidden : ℕ := 0\n\ninstance instC : C := ⟨hidden⟩")],
          "expect": {"only_b_has": ["KPlant.hidden"], "differing_has": ["KPlant.instC"],
                     "differing_lacks": ["KPlant.wrap"]}},
    "e": {"what": "new KPlant.viaImplicit reached only through an implicit argument",
          "edits": [("def g {k : ℕ}", "def viaImplicit : ℕ := 0\n\ndef g {k : ℕ}"),
                    ("g (k := 0)", "g (k := viaImplicit)")],
          "expect": {"only_b_has": ["KPlant.viaImplicit"], "differing_has": ["KPlant.wrap"]}},
    "g": {"what": "KPlant.S field a : ℕ -> ℤ",
          "edits": [("  a : ℕ\n", "  a : ℤ\n")],
          "expect": {"differing_has": ["KPlant.S.mk"]}},
}

RENAME_RE = re.compile(r"(?<![\w.'])riemannZeta(?![\w'])")


def rz_source(short: Path) -> Path:
    p = short / ".lake" / "packages" / "mathlib" / RZ_REL.with_suffix(".lean")
    if not p.exists():
        raise SystemExit(f"REFUSED: {p} not found; the SHORT project must be built with its Mathlib package")
    return p


def compile_module(short: Path, mod_rel: Path, text: str, shadow: Path, extra: list[str]) -> dict:
    """Write SRC/<mod_rel>.lean, compile it with the SHORT project's lean into SHADOW/<mod_rel>.olean."""
    if shadow.exists():
        shutil.rmtree(shadow)
    src = shadow.parent / (shadow.name + "_src")
    if src.exists():
        shutil.rmtree(src)
    f = src / mod_rel.with_suffix(".lean")
    f.parent.mkdir(parents=True)
    f.write_text(text, encoding="utf-8")
    o = shadow / mod_rel.with_suffix(".olean")
    o.parent.mkdir(parents=True)
    cmd = [K.which_lake(), "env", "lean", *extra, "-R", str(src), "-o", str(o), str(f)]
    t0 = time.time()
    p = subprocess.run(cmd, cwd=str(short), capture_output=True, text=True, encoding="utf-8", errors="replace")
    rec = {"cmd": cmd, "rc": p.returncode, "seconds": round(time.time() - t0, 1), "source_sha256": K.sha256_file(f),
           "tail": (p.stdout + p.stderr)[-4000:], "olean": str(o)}
    if p.returncode != 0 or not o.exists():
        raise SystemExit("REFUSED: plant module did not compile\n" + json.dumps(rec, indent=1))
    rec["olean_sha256"] = K.sha256_file(o)
    return rec


def run_plants(short: Path, out: Path, lean_args: list[str]) -> dict:
    short = short.resolve()
    out.mkdir(parents=True, exist_ok=True)
    work = out / "work"
    rec = {"label": K.LABEL, "tool_shas": {**K.tool_shas(), "rh_instance.py": K.sha256_file(Path(__file__))},
           "short": K.pins(short),
           "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "builds": {}, "plants": {}}
    rz_text = rz_source(short).read_text(encoding="utf-8")
    if rz_text.count(RH_LINE) != 1:
        raise SystemExit(f"REFUSED: RiemannHypothesis's body line not found exactly once in {rz_source(short)}")
    md = MATHLIB_D + lean_args
    fails: list[str] = []

    def cmp(label, sh_a, sh_b, decl, imp, expect=None, empty=False):
        (out / label).mkdir(parents=True, exist_ok=True)
        r = K.compare_dirs(short, short, decl, decl, [imp], [imp], sh_a, sh_b, out / label, same_ok=True)
        d = r["diff"]
        pl = K.planted(d, None)
        fl = []
        if empty and not K.is_empty(d):
            fl.append(f"{label}: diff not empty ({len(d['differing'])} differing, {len(d['only_a'])}/"
                      f"{len(d['only_b'])} one-sided, bad {d['bad_a'][:2]}{d['bad_b'][:2]})")
        if expect:
            fl += K.check_expect(label, d, pl, expect, r["ea"], r["eb"])
        rec["plants"][label] = {"planted": pl, "walked": [d["walked_a"], d["walked_b"]],
                                "caught": not fl, "fails": fl}
        fails.extend(fl)
        return r

    # f: self on the real R0
    (out / "f").mkdir(parents=True, exist_ok=True)
    f = K.compare_dirs(short, short, RH, RH, [RZ_MOD], [RZ_MOD], [], [], out / "f", self_mode=True)
    okf = f["manifest"]["verdict"].startswith("SELF PASS")
    rec["plants"]["f"] = {"verdict": f["manifest"]["verdict"], "caught": okf,
                          "walked": [f["diff"]["walked_a"], f["diff"]["walked_b"]]}
    if not okf:
        fails.append("f: self-compare not empty")
    r0_names = set(f["ea"].consts)

    # z0, a, c: RiemannZeta.lean recompiled into a shadow
    variants = {"z0": rz_text,
                "a": rz_text.replace(RH_LINE, RH_LINE.replace("s.re = 1 / 2", "s.re = 2 / 1")),
                "c": RENAME_RE.sub("riemannZetaK", rz_text)}
    for v, txt in variants.items():
        rec["builds"][v] = compile_module(short, RZ_REL, txt, work / f"shadow_{v}", md)
    cmp("z0", [], [work / "shadow_z0"], RH, RZ_MOD, empty=True)
    cmp("a", [], [work / "shadow_a"], RH, RZ_MOD,
        expect={"differing_eq": [RH], "only_a_eq": [], "only_b_eq": []})
    cmp("c", [], [work / "shadow_c"], RH, RZ_MOD,
        expect={"only_a_has": ["riemannZeta"], "only_b_has": ["riemannZetaK"], "differing_has": [RH]})

    # KPlant: base k0 and b, d, e, g
    rec["builds"]["k0"] = compile_module(short, Path("KPlant"), KPLANT, work / "shadow_k0", md)
    for name, p in KPLANTS.items():
        rec["builds"][name] = compile_module(short, Path("KPlant"), K.apply_edits(KPLANT, p["edits"]),
                                             work / f"shadow_{name}", md)
        r = cmp(name, [work / "shadow_k0"], [work / f"shadow_{name}"], "KPlant.wrap", "KPlant", expect=p["expect"])
        if name == "b":
            lost = sorted(r0_names - set(r["ea"].consts))
            rec["kplant_crosses_r0"] = {"r0_walked": len(r0_names), "kplant_walked": len(r["ea"].consts),
                                        "r0_names_not_in_kplant_walk": lost[:20]}
            if lost:
                fails.append(f"KPlant walk lacks {len(lost)} of R0's closure names")
    rec.update({"all_caught": not fails, "fails": fails,
                "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
    (out / "rh_plants.json").write_text(json.dumps(rec, indent=1), encoding="utf-8")
    for k, v in rec["plants"].items():
        print(f"{K.LABEL} RH plant {k}: {'CAUGHT' if v['caught'] else 'MISSED'} walked {v.get('walked')}")
    print(f"{K.LABEL} RH plants {'PASS' if not fails else 'FAIL'} ({'; '.join(fails) or 'all caught'}) out {out}")
    return rec


def run_rootcheck(d: Path, top: str, out: Path) -> dict:
    d = d.resolve()
    out.mkdir(parents=True, exist_ok=True)
    small = K.run_export(d, [RZ_MOD], [RH], out / "r0.export.tsv")
    full = K.run_export(d, [top], [RH], out / "top.export.tsv")
    es, ef = K.Export(out / "r0.export.tsv"), K.Export(out / "top.export.tsv")
    ts, tf = es.write_table(out / "r0.hashes.tsv"), ef.write_table(out / "top.hashes.tsv")
    rec = {"label": K.LABEL, "dir": str(d), "pins": K.pins(d), "tool_shas": K.tool_shas(),
           "r0": {"export": small, "walked": len(es.consts), "table_sha256": ts},
           "top": {"export": full, "walked": len(ef.consts), "table_sha256": tf},
           "byte_equal": ts == tf and not es.bad_nodes and not ef.bad_nodes,
           "githash": es.h("lean_githash")}
    (out / "rootcheck.json").write_text(json.dumps(rec, indent=1), encoding="utf-8")
    print(f"{K.LABEL} rootcheck {'EQUAL' if rec['byte_equal'] else 'DIFFERENT'}: R0 walked {len(es.consts)} "
          f"table {ts[:16]}, top walked {len(ef.consts)} table {tf[:16]}; out {out}")
    return rec


def run_head(d: Path, top: str, decl: str, out: Path) -> dict:
    """The cheap-route precondition: the top decl's type printed from inside Lean in the built environment."""
    K.run_export(d.resolve(), [top], [decl], out / "head.export.tsv", proof_refs=False)
    e = K.Export(out / "head.export.tsv")
    r = {"decl": decl, "kind": e.h("root_kind"), "type_head": e.h("root_type_head"),
         "bare_const": e.h("root_type_is_bare_const"), "module": e.h("root_module"), "githash": e.h("lean_githash")}
    r["cheap_route_open"] = r["bare_const"] == ["1"] and r["type_head"] == [RH]
    print(f"{K.LABEL} head {d.name}: {decl} : {r['type_head']} bare={r['bare_const']} -> cheap route "
          f"{'OPEN' if r['cheap_route_open'] else 'CLOSED'}")
    return r


def main(argv=None) -> int:
    for st in (sys.stdout, sys.stderr):
        st.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    p = sp.add_parser("plants")
    p.add_argument("--short", required=True)
    p.add_argument("--out")
    p.add_argument("--lean-arg", action="append", default=[])
    r = sp.add_parser("rootcheck")
    r.add_argument("--dir", required=True)
    r.add_argument("--top-import", default="Main")
    r.add_argument("--top-decl", default="riemannHypothesis")
    r.add_argument("--out")
    a = sp.add_parser("all")
    a.add_argument("--long", required=True)
    a.add_argument("--short-a", required=True)
    a.add_argument("--short-b")
    a.add_argument("--top-import", default="Main")
    a.add_argument("--top-import-long", default="Statements",
                   help="LONG's top root: Main's closure is ~175k LONG modules, never built here (Forge #81553); "
                        "Statements is Architect's root (ii), AMENDMENT 11f")
    a.add_argument("--top-decl", default="riemannHypothesis")
    a.add_argument("--tc-a", required=True)
    a.add_argument("--tc-b", required=True)
    a.add_argument("--lean-arg", action="append", default=[])
    a.add_argument("--out")
    a.add_argument("--long-iia", required=True,
                   help="(ii-a)'s output JSON (Forge's): {\"head\": \"RiemannHypothesis\", \"error\": null, ...}")
    a.add_argument("--long-evidence", action="append", default=[],
                   help="(ii-b)/(ii-c) census outputs and scripts, carried into the package with their sha256")
    a.add_argument("--resume", action="store_true",
                   help="all: reuse --out's all.json; a stage already passed is skipped (Hearth #81681: A first, B after grh builds)")
    x = ap.parse_args(argv)
    stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    base = Path(x.out).resolve() if x.out else K.HERE / "out" / f"rh-{x.cmd}-{stamp}"
    if x.cmd == "plants":
        return 0 if run_plants(Path(x.short), base, x.lean_arg)["all_caught"] else 7
    if x.cmd == "rootcheck":
        rc = run_rootcheck(Path(x.dir), x.top_import, base)
        run_head(Path(x.dir), x.top_import, x.top_decl, base)
        return 0 if rc["byte_equal"] else 8
    # all: the one command (Hearth #81529 item 5). Each stage stops the chain on failure.
    # rh_instance.py decides plants, routes and order, so its sha is part of the run (Sage #81685 item 1)
    run_args = {k: v for k, v in vars(x).items() if k not in ("cmd", "out", "resume", "short_b")}
    summary = {"label": K.LABEL, "tool_shas": {**K.tool_shas(), "rh_instance.py": K.sha256_file(Path(__file__))},
               "args": run_args, "started": stamp, "stages": {},
               # roles for package.py's path rewrite (Hearth #81662): each project dir becomes <NAME>
               "projects": {k: str(Path(v).resolve()) for k, v in
                            (("LONG", x.long), ("SHORT_A", x.short_a), ("SHORT_B", x.short_b)) if v},
               "toolchains": {"a": x.tc_a, "b": x.tc_b}}
    prior = {}
    if x.resume:
        if not x.out or not (base / "all.json").exists():
            raise SystemExit("REFUSED: --resume needs --out naming a run with an all.json")
        old = json.loads((base / "all.json").read_text(encoding="utf-8"))
        if old.get("tool_shas") != summary["tool_shas"]:
            raise SystemExit("REFUSED: --resume across a tool change; the stages would not be one run")
        # every argument but --short-b must match (a)'s (Sage #81685 item 2)
        diff = {k: (old.get("args", {}).get(k), v) for k, v in run_args.items() if old.get("args", {}).get(k) != v}
        if diff:
            raise SystemExit(f"REFUSED: --resume with different arguments {diff}; only --short-b may be added")
        for k, v in old.get("projects", {}).items():
            if k in summary["projects"] and summary["projects"][k] != v:
                raise SystemExit(f"REFUSED: --resume with {k} at a different directory")
        summary["projects"] = {**old.get("projects", {}), **summary["projects"]}
        summary["started"] = old.get("started")
        summary["resumed"] = old.get("resumed", []) + [stamp]
        summary["stages"] = {k: v for k, v in old.get("stages", {}).items() if v.get("ok")}
        prior = summary["stages"]

    def stage(name, rc_ok, payload):
        summary["stages"][name] = {**payload, "ok": bool(rc_ok)}
        (base / "all.json").write_text(json.dumps(summary, indent=1, default=str), encoding="utf-8")
        if not rc_ok:
            print(f"{K.LABEL} STOPPED at {name}")
            raise SystemExit(9)

    base.mkdir(parents=True, exist_ok=True)
    def done(name):
        if name in prior:
            print(f"{K.LABEL} {name}: passed in this run already, skipped (--resume)")
            return True
        return False

    if not done("toy_selftest"):
        rc = K.main(["selftest", "--tc-a", x.tc_a, "--tc-b", x.tc_b, "--out", str(base / "selftest")])
        stage("toy_selftest", rc == 0, {"rc": rc})
    shorts = [("short_a", Path(x.short_a))] + ([("short_b", Path(x.short_b))] if x.short_b else [])
    for nm, d in shorts:
        if done(f"rh_plants_{nm}"):
            continue
        rec = run_plants(d, base / f"plants_{nm}", x.lean_arg)
        stage(f"rh_plants_{nm}", rec["all_caught"], {"fails": rec["fails"]})
    # LONG is established by (ii-a)/(ii-b), not by a head check: its top root is never built, and Statements
    # holds no riemannHypothesis (Architect #81688 items 1-2, AMENDMENT 11f/11g). (ii-a)'s output must name
    # Mathlib's RiemannHypothesis as the statement line's head, with no error; otherwise LONG is NOT ESTABLISHED.
    # LONG's tree, checked on every start and every resume, never skipped (Sage #81703 item 3): a plant left in
    # src/Statements.lean by a crashed (ii-c), or an olean lake's trace says is stale, refuses the run.
    stm = Path(x.long).resolve() / "src" / "Statements.lean"
    oleans = [p for p in (Path(x.long).resolve() / ".lake" / "build").rglob("Statements.olean")]         if (Path(x.long).resolve() / ".lake" / "build").exists() else []
    tree = {"statements_sha256": K.sha256_file(stm) if stm.exists() else None,
            "oleans": [str(p) for p in oleans]}
    tree["source_at_pin"] = tree["statements_sha256"] == LONG_STATEMENTS_SHA
    # Information only: long_iia's finally rewrites the pinned bytes AFTER the restored build, so the source's mtime
    # can be newer than an olean built from those same bytes (run (a) 4th invocation, 10:50:56Z vs 10:50:27Z).
    tree["olean_newer"] = bool(oleans) and stm.exists() and all(p.stat().st_mtime > stm.stat().st_mtime for p in oleans)
    # The gate: lake's own content-hash trace. `lake build --no-build Statements` exits 0 only when every trace
    # matches the current source (nonzero when a rebuild would be needed); it builds and writes nothing.
    nb = subprocess.run([K.which_lake(), "build", "--no-build", "Statements"], cwd=str(Path(x.long).resolve()),
                        capture_output=True, text=True, encoding="utf-8", errors="replace")
    tree["lake_no_build_rc"] = nb.returncode
    tree["lake_no_build_tail"] = (nb.stdout + nb.stderr)[-1500:]
    tree["olean_up_to_date"] = bool(oleans) and nb.returncode == 0
    summary["stages"].pop("long_tree", None)
    # long_iia's only other write is iia/; its finally removes it, so one left means that finally crashed (Forge #81710)
    tree["iia_dir_absent"] = not (Path(x.long).resolve() / "iia").exists()
    lr = Path(x.long).resolve()
    tree["lake_files"] = {n: (K.sha256_file(lr / n) if (lr / n).exists() else None) for n in LONG_LAKE_FILES}
    tree["lake_files_at_pin"] = tree["lake_files"] == LONG_LAKE_FILES and not (lr / "lakefile.lean").exists()
    stage("long_tree", tree["source_at_pin"] and tree["olean_up_to_date"] and tree["iia_dir_absent"]
          and tree["lake_files_at_pin"], tree)
    if not done("long_iia"):
        f = Path(x.long_iia).resolve()
        j = json.loads(f.read_text(encoding="utf-8")) if f.exists() else {}
        # Architect #81699 item 2: Forge's own verdicts (ii-a) AND (ii-c), at LONG's pinned rev, base head rc 0;
        # plus Forge's #81700 head/error fields. Every condition is listed with its value in the stage record.
        v, base_run = j.get("verdict") or {}, (j.get("runs") or {}).get("base") or {}
        conds = {"verdict.ii_a == PASS": v.get("ii_a") == "PASS", "verdict.ii_c == PASS": v.get("ii_c") == "PASS",
                 f"rev == {LONG_REV}": j.get("rev") == LONG_REV, "runs.base.head_rc == 0": base_run.get("head_rc") == 0,
                 f"head == {RH}": j.get("head") == RH, "error is null": j.get("error") is None}
        # the summary belongs to these logs, not to an earlier run (Sage #81703 item 1)
        logsha = j.get("log_sha256") or {}
        for lg in IIA_LOGS:
            lp = f.parent / lg
            conds[f"{lg} sha256 == summary.log_sha256"] = lp.exists() and logsha.get(lg) == K.sha256_file(lp)
        ok = all(conds.values())
        stage("long_iia", ok, {"file": str(f), "sha256": K.sha256_file(f) if f.exists() else None,
                               "conditions": conds, "failed": [k for k, c in conds.items() if not c],
                               "verdict": "ESTABLISHED" if ok else "LONG NOT ESTABLISHED"})
    if not done("long_evidence"):
        ev = [Path(e).resolve() for e in x.long_evidence]
        miss = [str(e) for e in ev if not e.exists()]
        stage("long_evidence", not miss, {"files": {str(e): K.sha256_file(e) for e in ev if e.exists()},
                                          "missing": miss})
    summary["evidence"] = [x.long_iia, *[str(Path(x.long_iia).resolve().parent / lg) for lg in IIA_LOGS], *x.long_evidence]
    heads = {}
    for nm, d in [("long", Path(x.long))] + shorts:
        if done(f"rootcheck_{nm}"):
            heads[nm] = prior[f"rootcheck_{nm}"].get("head")
            continue
        top = x.top_import_long if nm == "long" else x.top_import
        rcd = run_rootcheck(d, top, base / f"rootcheck_{nm}")
        if nm == "long":
            # an extra stage, labelled so: root equality is a page check on SHORT only (Architect #81688 item 3)
            stage("rootcheck_long", rcd["byte_equal"], {"byte_equal": rcd["byte_equal"], "page_check": False,
                                                       "note": "extra: R0 vs Statements on LONG; not a page check"})
            continue
        heads[nm] = run_head(d, top, x.top_decl, base / f"rootcheck_{nm}")
        # SHORT's head CLOSED is a stop with that reason; no mixed LONG-R0 vs SHORT-top route (#81688 item 2)
        ok = rcd["byte_equal"] and heads[nm]["cheap_route_open"]
        stage(f"rootcheck_{nm}", ok, {"byte_equal": rcd["byte_equal"], "head": heads[nm], "page_check": True,
                                      "stop_reason": None if ok else
                                      ("SHORT CLOSED" if not heads[nm]["cheap_route_open"] else "R0 != top")})
    if not done("self_long"):
        rcs = K.main(["self", "--a", x.long, "--decl", RH, "--import", RZ_MOD, "--out", str(base / "self_long")])
        stage("self_long", rcs == 0, {"rc": rcs})
    for nm, d in shorts:
        if done(f"compare_long_{nm}"):
            continue
        # One route only: RiemannHypothesis's closure under the one-module root, on both sides (11f; #81688)
        rcc = K.main(["compare", "--a", x.long, "--b", str(d), "--decl", RH, "--import", RZ_MOD,
                      "--out", str(base / f"compare_long_{nm}")])
        stage(f"compare_long_{nm}", rcc == 0, {"rc": rcc, "route": "R0",
                                                "manifest": str(base / f"compare_long_{nm}" / "manifest.json")})
    if x.short_b and not done("compare_short_b_short_a"):
        rcc = K.main(["compare", "--a", x.short_b, "--b", x.short_a, "--decl", RH, "--import", RZ_MOD,
                      "--same-toolchain-ok", "--out", str(base / "compare_short_b_short_a")])
        stage("compare_short_b_short_a", rcc == 0, {"rc": rcc})
    print(f"{K.LABEL} all stages ran; read {base / 'all.json'} and each compare's manifest.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
