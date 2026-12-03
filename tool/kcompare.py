#!/usr/bin/env python3
"""kcompare -- compare one Lean declaration's kernel closure between two lake projects (TRIAGE).

  python kcompare.py compare --a DIR --b DIR --decl NAME [--decl-b NAME] [--import MOD ...] [--import-b MOD ...]
                             [--shadow-a DIR] [--shadow-b DIR] [--same-toolchain-ok] [--text-changed FILE]
                             [--out DIR] [--label L]
  python kcompare.py self    --a DIR --decl NAME [--import MOD ...] [--out DIR]       (plant f: two exports, 0 diff)
  python kcompare.py selftest --tc-a TOOLCHAIN --tc-b TOOLCHAIN [--out DIR]          (toy plants a-g)
  python kcompare.py unittest                                                         (driver only, no Lean)

Each side is exported by kexport.lean under that project's own lean-toolchain and lake-manifest
(`lake env lean --run kexport.lean ...`, cwd = the project). Nothing here is specific to one statement.

The identity of a constant is a Merkle sha256 over kexport's node table: binder NAMES and mdata are
not part of it (Architect AMENDMENT 11e; the kernel binds by de Bruijn index and sees through mdata), so
a pass is worded "identical as the KERNEL reads them" (Sage #81542 item 3), never "as Lean reads them":
the elaborator reads binder names (named arguments). Binder INFO, letE's nonDep flag, universe levels
(params by position, #0 #1 ..: Sage #81609 item 2; real names on unhashed U lines), the level-param
count, literals, proj's structure name and index, every referenced constant's name and
every kind-specific field are hashed. A constant's own name is not hashed
(so a rename with the same content shows as two one-sided names with equal hashes). Expr.hash and pp
are never used.

Verdict rule: a compare prints a verdict only when a selftest record exists for this exact kexport.lean
and kcompare.py (sha256) and the selftest caught every plant. Otherwise it prints the tables and the
diff and says NO VERDICT.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
KEXPORT = HERE / "kexport.lean"
RECORDS = HERE / "selftest_records"
LABEL = "TRIAGE"


# ---------------------------------------------------------------- small helpers
def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def tool_shas() -> dict:
    return {"kexport.lean": sha256_file(KEXPORT), "kcompare.py": sha256_file(Path(__file__).resolve())}


def tree_sha(d: Path) -> dict:
    """sha256 over sorted (relative path, file sha256) of the project's own files, .lake/.git excluded."""
    rows = []
    for root, dirs, files in os.walk(d):
        dirs[:] = sorted(x for x in dirs if x not in (".lake", ".git", "__pycache__"))
        for fn in sorted(files):
            p = Path(root) / fn
            rows.append(f"{p.relative_to(d).as_posix()}\t{sha256_file(p)}")
    rows.sort()
    return {"files": len(rows), "sha256": sha256_bytes("\n".join(rows).encode())}


def git_head(d: Path) -> str | None:
    try:
        o = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True)
        return o.stdout.strip() if o.returncode == 0 else None
    except OSError:
        return None


def pins(d: Path) -> dict:
    tc = (d / "lean-toolchain").read_text(encoding="utf-8").strip() if (d / "lean-toolchain").exists() else None
    pk = []
    mf = d / "lake-manifest.json"
    if mf.exists():
        for p in json.loads(mf.read_text(encoding="utf-8")).get("packages", []):
            pk.append({"name": p.get("name"), "rev": p.get("rev"), "url": p.get("url")})
    return {"dir": str(d), "lean_toolchain": tc, "packages": pk, "tree": tree_sha(d), "git_head": git_head(d),
            "lake_manifest_sha256": sha256_file(mf) if mf.exists() else None}


def toolchain_dir(tc: str) -> Path:
    elan = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))  # elan's home may move (Sage #81663)
    return elan / "toolchains" / tc.replace("/", "--").replace(":", "---")


def which_lake() -> str:
    lk = shutil.which("lake")
    if not lk:
        # elan's own proxy, which a non-login shell may not have on PATH (it dispatches on each project's lean-toolchain)
        elan = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan")) / "bin"
        lk = next((str(p) for p in (elan / "lake.exe", elan / "lake") if p.exists()), None)
    if not lk:
        raise SystemExit("REFUSED: no `lake` on PATH or in elan's bin (elan's proxy is needed so each side uses "
                         "its own toolchain)")
    return lk


# ---------------------------------------------------------------- default --import
DECL_RE = r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|public\s+)*" \
          r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+{name}\b"


def default_import(d: Path, decl: str) -> str:
    """The decl's own module, found from the project's own sources (not packages). Refuses if not exactly one."""
    src = "."
    lf = d / "lakefile.toml"
    if lf.exists():
        m = re.search(r'^srcDir\s*=\s*"([^"]+)"', lf.read_text(encoding="utf-8"), re.M)
        if m:
            src = m.group(1)
    root = (d / src).resolve()
    last = decl.split(".")[-1]
    pats = [re.compile(DECL_RE.format(name=re.escape(decl)), re.M)]
    if last != decl:
        pats.append(re.compile(DECL_RE.format(name=re.escape(last)), re.M))
    hits = []
    for p in root.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        t = p.read_text(encoding="utf-8", errors="replace")
        if any(x.search(t) for x in pats):
            hits.append(p)
    if len(hits) != 1:
        raise SystemExit(f"REFUSED: --import not given and {len(hits)} source files declare {decl} under {root}; "
                         f"pass --import MODULE ({[str(h) for h in hits[:5]]})")
    return ".".join(hits[0].relative_to(root).with_suffix("").parts)


# ---------------------------------------------------------------- export
class ExportError(RuntimeError):
    pass


OVERLAY_HOME = HERE / "out" / ".overlays"   # outside every run dir: runkit's size walk and package.py's rglob both
#                                           follow junctions, so an overlay is never left inside a walked tree


def lean_path(d: Path) -> list[Path]:
    """LEAN_PATH exactly as `lake env` sets it in project D (the roots Lean searches after any --shadow)."""
    p = subprocess.run([which_lake(), "env", sys.executable, "-c", "import os;print(os.environ.get('LEAN_PATH',''))"],
                       cwd=str(d), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if p.returncode != 0:
        raise ExportError("lake env failed in %s: %s" % (d, (p.stdout + p.stderr)[-1000:]))
    return [Path(x) for x in p.stdout.strip().split(os.pathsep) if x]


def _junction(src: Path, dst: Path) -> None:
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(src), str(dst))
    else:
        os.symlink(src, dst, target_is_directory=True)


def _mirror(src: Path, shd: Path, dst: Path) -> dict:
    """DST = SRC with SHD's files laid over it. A module SHD provides takes ALL its parts from SHD (none of SRC's
    .olean/.olean.server/.olean.private/.ir/... of that module survive); a subdirectory SHD does not enter is a
    junction to SRC's; every other file is a hard link to SRC's (read only, never written)."""
    dst.mkdir(parents=True)
    n = {"junctions": 0, "links": 0, "shadow_files": 0}
    stems = {f.name.split(".")[0] for f in shd.iterdir() if f.is_file()}
    for e in sorted(src.iterdir()):
        if e.is_dir():
            if (shd / e.name).is_dir():
                for k, v in _mirror(e, shd / e.name, dst / e.name).items():
                    n[k] += v
            else:
                _junction(e, dst / e.name)
                n["junctions"] += 1
        elif e.name.split(".")[0] not in stems:
            os.link(e, dst / e.name)
            n["links"] += 1
    for f in shd.iterdir():
        if f.is_file():
            shutil.copy2(f, dst / f.name)
            n["shadow_files"] += 1
        elif f.is_dir() and not (src / f.name).is_dir():
            shutil.copytree(f, dst / f.name)
    return n


def shadow_overlays(d: Path, shadow: list[Path]) -> tuple[list[Path], Path | None, dict]:
    """Lean finds module P.X.Y in the FIRST search root holding a directory P (or P.olean), and only there
    (SearchPath.findWithExt). A shadow holding Mathlib/.../RiemannZeta.olean alone would therefore capture every
    Mathlib import and miss the rest. For each shadow top-level directory P that a LEAN_PATH root also holds, the
    export gets an overlay: the root Lean would have used without the shadow, mirrored, with the shadow laid over
    it. A shadow whose top-level names are its own (the toy plants) is passed through unchanged."""
    lp = lean_path(d) if any(c.is_dir() for s in shadow for c in s.iterdir()) else []
    out_dirs, tmp, info = [], None, {}
    for s in shadow:
        hit = [c.name for c in s.iterdir() if c.is_dir() and any((r / c.name).is_dir() for r in lp)]
        if not hit:
            out_dirs.append(s)
            continue
        if tmp is None:
            OVERLAY_HOME.mkdir(parents=True, exist_ok=True)
            tmp = Path(tempfile.mkdtemp(prefix="ov_", dir=str(OVERLAY_HOME)))
        o = tmp / str(len(out_dirs))
        o.mkdir()
        for c in s.iterdir():
            if c.name in hit:
                root = next(r for r in lp if (r / c.name).is_dir())
                info[f"{s.name}/{c.name}"] = {"mirrors": str(root / c.name), **_mirror(root / c.name, c, o / c.name)}
            elif c.is_dir():
                shutil.copytree(c, o / c.name)
            else:
                shutil.copy2(c, o / c.name)
        out_dirs.append(o)
    return out_dirs, tmp, info


def run_export(d: Path, imports: list[str], roots: list[str], out: Path, shadow: list[Path] | None = None,
               proof_refs: bool = True) -> dict:
    sh, tmp, ov = shadow_overlays(d, list(shadow or []))
    try:
        return _run_export(d, imports, roots, out, sh, proof_refs, list(shadow or []), ov)
    finally:
        if tmp is not None:
            shutil.rmtree(tmp)   # removes the junctions, never their targets (checked: Python 3.12 rmtree)


def _run_export(d, imports, roots, out, sh, proof_refs, shadow_given, ov) -> dict:
    cmd = [which_lake(), "env", "lean", "--run", str(KEXPORT), "--out", str(out)]
    for m in imports:
        cmd += ["--import", m]
    for r in roots:
        cmd += ["--root", r]
    for s in sh:
        cmd += ["--shadow", str(s)]
    if not proof_refs:
        cmd += ["--no-proof-refs"]
    out.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    p = subprocess.run(cmd, cwd=str(d), capture_output=True, text=True, encoding="utf-8", errors="replace")
    rec = {"cmd": cmd, "cwd": str(d), "rc": p.returncode, "seconds": round(time.time() - t0, 1),
           "stdout_tail": p.stdout[-2000:], "stderr_tail": p.stderr[-4000:], "out": str(out),
           "shadow": [str(x) for x in shadow_given], "overlay": ov}
    if p.returncode != 0 or not out.exists():
        raise ExportError(json.dumps(rec, indent=1))
    rec["out_sha256"] = sha256_file(out)
    return rec


# ---------------------------------------------------------------- parse + Merkle
def _H(*parts) -> bytes:
    h = hashlib.sha256()
    for x in parts:
        b = x if isinstance(x, bytes) else str(x).encode("utf-8")
        h.update(len(b).to_bytes(4, "big"))
        h.update(b)
    return h.digest()


class Export:
    def __init__(self, path: Path):
        self.path = Path(path)
        self.header: list[tuple[str, str]] = []
        self.consts: dict[str, dict] = {}
        self.missing: list[str] = []
        self.proof_only: list[str] = []
        self.counts: dict[str, int] = {}
        self.bad_nodes: list[str] = []
        self._parse()

    def h(self, key: str) -> list[str]:
        return [v for k, v in self.header if k == key]

    def _parse(self):
        node: dict[int, bytes] = {}
        rules: dict[str, list[bytes]] = {}
        pending = []
        with open(self.path, encoding="utf-8") as f:
            for line in f:
                t = line.rstrip("\n").split("\t")
                tag = t[0]
                if tag == "H":
                    self.header.append((t[1], t[2] if len(t) > 2 else ""))
                elif tag == "L":
                    i, k = int(t[1]), t[2]
                    if k == "z":
                        node[i] = _H("L", "z")
                    elif k == "s":
                        node[i] = _H("L", "s", node[int(t[3])])
                    elif k in ("m", "i"):
                        node[i] = _H("L", k, node[int(t[3])], node[int(t[4])])
                    elif k == "p":
                        node[i] = _H("L", "p", t[3])
                    else:
                        self.bad_nodes.append(f"L{i}:{k}")
                        node[i] = _H("L", "BAD", k)
                elif tag == "E":
                    i, k = int(t[1]), t[2]
                    if k == "b":
                        node[i] = _H("E", "b", t[3])
                    elif k == "S":
                        node[i] = _H("E", "S", node[int(t[3])])
                    elif k == "c":
                        lv = [node[int(x)] for x in t[4].split(",")] if len(t) > 4 and t[4] else []
                        node[i] = _H("E", "c", t[3], *lv)
                    elif k == "a":
                        node[i] = _H("E", "a", node[int(t[3])], node[int(t[4])])
                    elif k in ("l", "P"):
                        node[i] = _H("E", k, t[3], node[int(t[4])], node[int(t[5])])
                    elif k == "t":
                        node[i] = _H("E", "t", t[3], node[int(t[4])], node[int(t[5])], node[int(t[6])])
                    elif k in ("n", "x"):
                        node[i] = _H("E", k, t[3] if len(t) > 3 else "")
                    elif k == "j":
                        node[i] = _H("E", "j", t[3], t[4], node[int(t[5])])
                    else:
                        self.bad_nodes.append(f"E{i}:{k}")
                        node[i] = _H("E", "BAD", k)
                elif tag == "K":
                    kind, name, lps, ty, val, extra = t[1], t[2], t[3], int(t[4]), t[5], t[6]
                    pending.append((kind, name, lps, node[ty], node[int(val)] if val != "-" else b"-", extra))
                elif tag == "R":
                    rules.setdefault(t[1], []).append(_H("R", t[2], t[3], node[int(t[4])]))
                elif tag == "X":
                    self.missing.append(t[1])
                elif tag == "Q":
                    self.proof_only.append(t[1])
                elif tag == "W":
                    self.counts[t[1]] = int(t[2])
        for kind, name, lps, ty, val, extra in pending:
            hh = _H("K", kind, lps, ty, val, extra, *rules.get(name, []))
            self.consts[name] = {"kind": kind, "hash": hh.hex()}
        if self.counts.get("walked") != len(self.consts):
            self.bad_nodes.append(f"walk count {self.counts.get('walked')} != K lines {len(self.consts)}")

    def table_lines(self) -> list[str]:
        return [f"{n}\t{c['kind']}\t{c['hash']}" for n, c in sorted(self.consts.items())]

    def write_table(self, p: Path) -> str:
        p.write_text("\n".join(self.table_lines()) + "\n", encoding="utf-8")
        return sha256_file(p)


def render(path: Path, names: list[str], cap: int = 4000) -> dict[str, str]:
    """A readable s-expression for each named constant's type and value (capped), for the diff text only."""
    want = set(names)
    lines: dict[int, list[str]] = {}
    ks: dict[str, list[str]] = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            t = line.rstrip("\n").split("\t")
            if t[0] in ("L", "E"):
                lines[int(t[1])] = t
            elif t[0] == "K" and t[2] in want:
                ks[t[2]] = t

    def lv(i):
        t = lines[i]
        k = t[2]
        return {"z": lambda: "0", "s": lambda: f"(succ {lv(int(t[3]))})", "m": lambda: f"(max {lv(int(t[3]))} {lv(int(t[4]))})",
                "i": lambda: f"(imax {lv(int(t[3]))} {lv(int(t[4]))})", "p": lambda: t[3]}.get(k, lambda: k)()

    def ex(i, budget):
        if budget[0] <= 0:
            return "…"
        budget[0] -= 1
        t = lines[i]
        k = t[2]
        if k == "b":
            return f"#{t[3]}"
        if k == "S":
            return f"(Sort {lv(int(t[3]))})"
        if k == "c":
            us = [lv(int(x)) for x in t[4].split(",")] if len(t) > 4 and t[4] else []
            return t[3] + (".{" + ",".join(us) + "}" if us else "")
        if k == "a":
            return f"({ex(int(t[3]), budget)} {ex(int(t[4]), budget)})"
        if k == "l":
            return f"(fun[{t[3]}] {ex(int(t[4]), budget)} => {ex(int(t[5]), budget)})"
        if k == "P":
            return f"(Π[{t[3]}] {ex(int(t[4]), budget)}, {ex(int(t[5]), budget)})"
        if k == "t":
            return f"(let[{t[3]}] {ex(int(t[4]), budget)} := {ex(int(t[5]), budget)}; {ex(int(t[6]), budget)})"
        if k == "n":
            return t[3]
        if k == "x":
            return repr(bytes.fromhex(t[3]).decode("utf-8", "replace"))
        if k == "j":
            return f"{ex(int(t[5]), budget)}.{t[3]}#{t[4]}"
        return k

    out = {}
    for n, t in ks.items():
        s = f"{t[1]} {n}.{{{t[3]}}} : {ex(int(t[4]), [cap])}"
        if t[5] != "-":
            s += f"\n  := {ex(int(t[5]), [cap])}"
        if t[6] not in ("-", ""):
            s += f"\n  [{t[6]}]"
        out[n] = s
    return out


# ---------------------------------------------------------------- diff
def diff(a: Export, b: Export, decl_a: str, decl_b: str) -> dict:
    na, nb = set(a.consts), set(b.consts)
    both = na & nb
    same = sorted(n for n in both if a.consts[n]["hash"] == b.consts[n]["hash"])
    differ = sorted(n for n in both if a.consts[n]["hash"] != b.consts[n]["hash"])
    # The two roots are compared with each other when their names differ (--decl-b).
    root_pair = None
    if decl_a != decl_b and decl_a in na and decl_b in nb:
        root_pair = {"a": decl_a, "b": decl_b, "equal": a.consts[decl_a]["hash"] == b.consts[decl_b]["hash"]}
    only_a = sorted(na - nb - ({decl_a} if root_pair else set()))
    only_b = sorted(nb - na - ({decl_b} if root_pair else set()))
    return {"walked_a": len(na), "walked_b": len(nb), "identical": len(same), "differing": differ,
            "only_a": only_a, "only_b": only_b, "root_pair": root_pair,
            "missing_a": sorted(a.missing), "missing_b": sorted(b.missing),
            "proof_only_a": sorted(a.proof_only), "proof_only_b": sorted(b.proof_only),
            "bad_a": a.bad_nodes, "bad_b": b.bad_nodes}


def is_empty(d: dict) -> bool:
    return (not d["differing"] and not d["only_a"] and not d["only_b"] and not d["missing_a"]
            and not d["missing_b"] and not d["bad_a"] and not d["bad_b"]
            and (d["root_pair"] is None or d["root_pair"]["equal"]))


def planted(d: dict, ref: dict | None) -> dict:
    """The part of diff d not already in the reference diff ref (same buckets, by name)."""
    if ref is None:
        return {k: list(d[k]) for k in ("differing", "only_a", "only_b")}
    return {k: sorted(set(d[k]) - set(ref[k])) for k in ("differing", "only_a", "only_b")}


# ---------------------------------------------------------------- selftest records
def selftest_ok(githashes: set[str]) -> dict | None:
    shas = tool_shas()
    if not RECORDS.exists():
        return None
    for p in sorted(RECORDS.glob("*.json")):
        try:
            r = json.loads(p.read_text(encoding="utf-8"))
        except ValueError:
            continue
        if (r.get("tool_shas") == shas and r.get("all_caught") is True
                and githashes <= set(r.get("githashes", []))):
            return {"record": str(p), **{k: r[k] for k in ("githashes", "finished")}}
    return None


# ---------------------------------------------------------------- compare
def side_export(d: Path, decl: str, imports: list[str] | None, out: Path, shadow: list[Path] | None) -> tuple[Export, dict]:
    imports = imports or [default_import(d, decl)]
    rec = run_export(d, imports, [decl], out, shadow)
    return Export(out), rec


def cmd_compare(args) -> int:
    a_dir, b_dir = Path(args.a).resolve(), Path(args.b).resolve()
    decl_b = args.decl_b or args.decl
    out = Path(args.out or (HERE / "out" / (args.label or time.strftime("cmp-%Y%m%dT%H%M%SZ", time.gmtime())))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    res = compare_dirs(a_dir, b_dir, args.decl, decl_b, args.import_a, args.import_b,
                       [Path(x) for x in args.shadow_a or []], [Path(x) for x in args.shadow_b or []],
                       out, args.same_toolchain_ok, args.text_changed)
    print(res["summary"])
    return 0 if res.get("ran") else 3


def compare_dirs(a_dir, b_dir, decl_a, decl_b, imp_a, imp_b, sh_a, sh_b, out: Path, same_ok=False,
                 text_changed=None, self_mode=False) -> dict:
    man = {"label": LABEL, "tool_shas": tool_shas(), "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "a": {"pins": pins(a_dir), "decl": decl_a, "shadow": [str(x) for x in sh_a]},
           "b": {"pins": pins(b_dir), "decl": decl_b, "shadow": [str(x) for x in sh_b]}}
    ea, ra = side_export(a_dir, decl_a, imp_a, out / "a.export.tsv", sh_a)
    eb, rb = side_export(b_dir, decl_b, imp_b, out / "b.export.tsv", sh_b)
    man["a"]["export"], man["b"]["export"] = ra, rb
    for s, e in (("a", ea), ("b", eb)):
        man[s]["lean_githash"] = e.h("lean_githash")
        man[s]["header"] = e.header
        man[s]["counts"] = e.counts
        man[s]["table_sha256"] = e.write_table(out / f"{s}.hashes.tsv")
    ga, gb = ea.h("lean_githash"), eb.h("lean_githash")
    if ga == gb and not (same_ok or self_mode):
        man["refused"] = f"both sides report lean_githash {ga}; a cross-version compare must see two toolchains " \
                         f"(pass --same-toolchain-ok for a same-version pair)"
        (out / "manifest.json").write_text(json.dumps(man, indent=1), encoding="utf-8")
        return {"ran": False, "summary": "REFUSED: " + man["refused"], "manifest": man}
    d = diff(ea, eb, decl_a, decl_b)
    if text_changed:
        names = [x.strip() for x in Path(text_changed).read_text(encoding="utf-8").splitlines() if x.strip()]
        inside = [n for n in names if n in ea.consts or n in eb.consts]
        d["text_changed"] = {"listed": len(names), "in_closure": len(inside),
                             "in_closure_identical": sorted(n for n in inside if n in ea.consts and n in eb.consts
                                                            and ea.consts[n]["hash"] == eb.consts[n]["hash"]),
                             "in_closure_differing_or_one_sided": sorted(
                                 n for n in inside if not (n in ea.consts and n in eb.consts
                                                           and ea.consts[n]["hash"] == eb.consts[n]["hash"]))}
    (out / "diff.json").write_text(json.dumps(d, indent=1), encoding="utf-8")
    shown = (d["differing"] + d["only_a"] + d["only_b"])[:60]
    ta = render(out / "a.export.tsv", shown)
    tb = render(out / "b.export.tsv", shown)
    with open(out / "diff.txt", "w", encoding="utf-8") as f:
        for n in shown:
            f.write(f"=== {n}\n--- a\n{ta.get(n, '(absent)')}\n+++ b\n{tb.get(n, '(absent)')}\n\n")
    st = selftest_ok({ga[0] if ga else "", gb[0] if gb else ""}) if not self_mode else None
    counts = (f"walked a {d['walked_a']} b {d['walked_b']}; identical {d['identical']}, differing "
              f"{len(d['differing'])}, only a {len(d['only_a'])}, only b {len(d['only_b'])}, missing a "
              f"{len(d['missing_a'])} b {len(d['missing_b'])}, proof-only a {len(d['proof_only_a'])} b "
              f"{len(d['proof_only_b'])}")
    if self_mode:
        verdict = "SELF " + ("PASS (0 differing, 0 one-sided, equal walk counts)" if is_empty(d)
                             and d["walked_a"] == d["walked_b"] else "FAIL")
    elif st is None:
        verdict = "NO VERDICT: no selftest record catches every plant for this exporter, driver and toolchain pair"
    elif is_empty(d):
        verdict = (f"IDENTICAL AS THE KERNEL READS THEM over the closure of {decl_a} / {decl_b}: same kernel declarations, "
                   f"same names, equal hashes (selftest {Path(st['record']).name})")
    else:
        verdict = f"DIFFERS: see diff.json and diff.txt (selftest {Path(st['record']).name})"
    man.update({"diff_sha256": sha256_file(out / "diff.json"), "counts_line": counts, "verdict": verdict,
                "selftest": st, "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "rerun": " ".join(sys.argv)})
    (out / "manifest.json").write_text(json.dumps(man, indent=1), encoding="utf-8")
    return {"ran": True, "diff": d, "manifest": man, "ea": ea, "eb": eb,
            "summary": f"{LABEL} {verdict}\n{counts}\nout {out}"}


def cmd_self(args) -> int:
    a = Path(args.a).resolve()
    out = Path(args.out or (HERE / "out" / time.strftime("self-%Y%m%dT%H%M%SZ", time.gmtime()))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    r = compare_dirs(a, a, args.decl, args.decl, args.import_a, args.import_a, [], [], out, self_mode=True)
    print(r["summary"])
    return 0 if r["manifest"]["verdict"].startswith("SELF PASS") else 4


# ---------------------------------------------------------------- toy selftest (plants a-g)
TOY = """namespace Toy

structure Pt where
  x : Nat
  y : Nat
  z : Nat

class Half (α : Type) where
  half : α

instance instHalfNat : Half Nat := ⟨2⟩

def bound : Nat := 2

def unused : Nat := 0

def idU.{u} (α : Sort u) (a : α) : α := a

structure Box.{u} (α : Type u) where
  x : α

def g {k : Nat} (p : Pt) : Prop := p.x = k

def Stmt : Prop := ∀ p : Pt, p.x + p.y ≤ bound → g (k := 1) p ∨ p.y = Half.half ∨ p.z = idU _ p.z ∨ (Box.mk p.z).x = p.z

theorem top : Stmt ∨ True := Or.inr trivial

end Toy
"""

# Each plant: list of (old, new) exact replacements (each old must occur once), and its check.
TOY_PLANTS = {
    "a": {"what": "a definition inside the closure changed (bound 2 -> 3)",
          "edits": [("def bound : Nat := 2", "def bound : Nat := 3")],
          "expect": {"differing_eq": ["Toy.bound"], "only_a_eq": [], "only_b_eq": []}},
    "b": {"what": "a definition outside the closure changed (unused 0 -> 1)",
          "edits": [("def unused : Nat := 0", "def unused : Nat := 1")],
          "expect": {"differing_eq": [], "only_a_eq": [], "only_b_eq": [], "absent": ["Toy.unused"]}},
    "c": {"what": "a closure constant renamed (bound -> bound2)",
          "edits": [("def bound : Nat := 2", "def bound2 : Nat := 2"), ("≤ bound →", "≤ bound2 →")],
          "expect": {"only_a_has": ["Toy.bound"], "only_b_has": ["Toy.bound2"], "differing_has": ["Toy.Stmt"]}},
    "d": {"what": "a new definition reached only through a typeclass instance",
          "edits": [("instance instHalfNat : Half Nat := ⟨2⟩",
                     "def helperInst : Nat := 2\n\ninstance instHalfNat : Half Nat := ⟨helperInst⟩")],
          "expect": {"only_b_has": ["Toy.helperInst"], "differing_has": ["Toy.instHalfNat"],
                     "differing_lacks": ["Toy.Stmt"]}},
    "e": {"what": "a new definition reached only through an implicit argument",
          "edits": [("def g {k : Nat}", "def helperImpl : Nat := 1\n\ndef g {k : Nat}"),
                    ("g (k := 1) p", "g (k := helperImpl) p")],
          "expect": {"only_b_has": ["Toy.helperImpl"], "differing_has": ["Toy.Stmt"]}},
    "g": {"what": "a structure field's type changed (Pt.z Nat -> Bool)",
          "edits": [("  z : Nat\n", "  z : Bool\n")],
          "expect": {"differing_has": ["Toy.Pt.mk"]}},
    "u": {"what": "a universe parameter renamed in a closure def and a closure structure (idU.{u}, Box.{u} -> .{w}): "
                  "type, value, ctor and recursor rules all renamed; the kernel sees no change "
                  "(Sage #81609 item 2, #81616 item 2)",
          "edits": [("def idU.{u} (α : Sort u)", "def idU.{w} (α : Sort w)"),
                    ("structure Box.{u} (α : Type u)", "structure Box.{w} (α : Type w)")],
          "expect": {"differing_eq": [], "only_a_eq": [], "only_b_eq": [], "walked_both": ["Toy.idU", "Toy.Box", "Toy.Box.mk", "Toy.Box.rec"]}},
    "v": {"what": "a universe-polymorphic closure def's body changed under the same type (idU := a -> id a); "
                  "must differ (Architect AMENDMENT 11h)",
          "edits": [("(a : α) : α := a\n", "(a : α) : α := id a\n")],
          "expect": {"differing_has": ["Toy.idU"], "only_a_eq": []}},
}


def apply_edits(text: str, edits) -> str:
    for old, new in edits:
        n = text.count(old)
        if n != 1:
            raise SystemExit(f"REFUSED: plant edit expects exactly one {old!r}, found {n}")
        text = text.replace(old, new)
    return text


def check_expect(name: str, d: dict, pl: dict, exp: dict, ea: Export | None, eb: Export | None) -> list[str]:
    fails = []
    for k, v in exp.items():
        if k.endswith("_eq"):
            b = k[:-3]
            if sorted(pl[b]) != sorted(v):
                fails.append(f"{name}: {b} is {pl[b][:8]} expected exactly {v}")
        elif k.endswith("_has"):
            b = k[:-4]
            for x in v:
                if x not in pl[b]:
                    fails.append(f"{name}: {x} missing from {b} ({pl[b][:8]})")
        elif k.endswith("_lacks"):
            b = k[:-6]
            for x in v:
                if x in pl[b]:
                    fails.append(f"{name}: {x} must not be in {b}")
        elif k == "walked_both":
            for x in v:
                for s, e in (("a", ea), ("b", eb)):
                    if e is not None and x not in e.consts:
                        fails.append(f"{name}: {x} not walked on side {s}; the plant never reached the closure")
        elif k == "absent":
            for x in v:
                for s, e in (("a", ea), ("b", eb)):
                    if e is not None and x in e.consts:
                        fails.append(f"{name}: {x} was walked on side {s}; it is outside the closure")
    return fails


def build_toy(dirp: Path, tc: str, text: str) -> dict:
    if dirp.exists():
        shutil.rmtree(dirp)
    dirp.mkdir(parents=True)
    (dirp / "lean-toolchain").write_text(tc + "\n", encoding="utf-8")
    (dirp / "lakefile.toml").write_text('name = "KToy"\ndefaultTargets = ["KToy"]\n\n[[lean_lib]]\nname = "KToy"\n',
                                        encoding="utf-8")
    (dirp / "KToy.lean").write_text(text, encoding="utf-8")
    t0 = time.time()
    p = subprocess.run([which_lake(), "build"], cwd=str(dirp), capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    rec = {"dir": str(dirp), "toolchain": tc, "rc": p.returncode, "seconds": round(time.time() - t0, 1),
           "tail": (p.stdout + p.stderr)[-3000:], "source_sha256": sha256_file(dirp / "KToy.lean")}
    if p.returncode != 0:
        raise SystemExit("REFUSED: toy build failed\n" + json.dumps(rec, indent=1))
    return rec


def cmd_selftest(args) -> int:
    for tc in (args.tc_a, args.tc_b):
        if not toolchain_dir(tc).exists():
            raise SystemExit(f"REFUSED: toolchain {tc} is not installed at {toolchain_dir(tc)}; this command does not "
                             f"download one (run `elan toolchain install {tc}` first)")
    out = Path(args.out or (HERE / "out" / time.strftime("selftest-%Y%m%dT%H%M%SZ", time.gmtime()))).resolve()
    work = out / "work"
    rec = {"label": LABEL, "tool_shas": tool_shas(), "toolchains": [args.tc_a, args.tc_b],
           "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "builds": [], "plants": {}}
    rec["builds"].append(build_toy(work / "base_a", args.tc_a, TOY))
    rec["builds"].append(build_toy(work / "base_b", args.tc_b, TOY))
    same = args.tc_a == args.tc_b
    fails: list[str] = []
    # (f) self-compare: base_a against itself, two separate exports.
    f = compare_dirs(work / "base_a", work / "base_a", "Toy.top", "Toy.top", ["KToy"], ["KToy"], [], [],
                     out / "f", self_mode=True)
    okf = f["manifest"]["verdict"].startswith("SELF PASS")
    rec["plants"]["f"] = {"what": "self-compare, two separate exports", "verdict": f["manifest"]["verdict"],
                          "caught": okf}
    if not okf:
        fails.append("f: self-compare not empty")
    ref = compare_dirs(work / "base_a", work / "base_b", "Toy.top", "Toy.top", ["KToy"], ["KToy"], [], [],
                       out / "ref", same_ok=True)
    rec["reference_diff"] = {k: ref["diff"][k] for k in ("walked_a", "walked_b", "differing", "only_a", "only_b")}
    for name, pdef in TOY_PLANTS.items():
        pd = work / f"plant_{name}"
        rec["builds"].append(build_toy(pd, args.tc_b, apply_edits(TOY, pdef["edits"])))
        r = compare_dirs(work / "base_a", pd, "Toy.top", "Toy.top", ["KToy"], ["KToy"], [], [], out / name,
                         same_ok=True)
        pl = planted(r["diff"], ref["diff"])
        fl = check_expect(name, r["diff"], pl, pdef["expect"], r["ea"], r["eb"])
        rec["plants"][name] = {"what": pdef["what"], "planted": pl, "walked": [r["diff"]["walked_a"],
                               r["diff"]["walked_b"]], "caught": not fl, "fails": fl}
        fails += fl
    gh = set()
    for s in ("f", "ref"):
        m = json.loads((out / s / "manifest.json").read_text(encoding="utf-8"))
        for side in ("a", "b"):
            gh.update(m[side].get("lean_githash", []))
    rec.update({"githashes": sorted(gh), "two_toolchains": not same and len(gh) == 2, "all_caught": not fails,
                "fails": fails, "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
    if same:
        rec["all_caught"] = False
        rec["fails"].append("tc-a equals tc-b: a selftest record needs two toolchains")
    (out / "selftest.json").write_text(json.dumps(rec, indent=1), encoding="utf-8")
    if rec["all_caught"]:
        RECORDS.mkdir(exist_ok=True)
        dst = RECORDS / f"selftest_{rec['finished'].replace(':', '')}.json"
        dst.write_text(json.dumps(rec, indent=1), encoding="utf-8")
    for k, v in rec["plants"].items():
        print(f"{LABEL} plant {k}: {'CAUGHT' if v['caught'] else 'MISSED'} -- {v['what']}")
    print(f"{LABEL} selftest {'PASS' if rec['all_caught'] else 'FAIL'} ({', '.join(rec['fails']) or 'all caught'}); "
          f"githashes {rec['githashes']}; out {out}")
    return 0 if rec["all_caught"] else 5


# ---------------------------------------------------------------- unit tests of the driver (no Lean)
def _write(p: Path, lines: list[str]):
    p.write_text("\n".join(lines) + "\n", encoding="utf-8")


def cmd_unittest(_args) -> int:
    import tempfile
    tmp = Path(tempfile.mkdtemp(dir=str(HERE)))
    ok = []

    def check(name, cond):
        ok.append((name, bool(cond)))
        print(("PASS " if cond else "FAIL ") + name)

    hdr = ["H\tformat\tkexport-1", "H\tlean_githash\tAAA"]
    base = hdr + ["L\t0\tz", "E\t1\tS\t0", "E\t2\tc\tNat\t", "E\t3\tn\t2", "E\t4\tP\td\t2\t1",
                  "K\tdefn\tTop\t\t1\t4\tsafe", "K\tinduct\tNat\t\t1\t-\tp=0", "W\twalked\t2"]
    # Same content, different node numbering and order.
    perm = hdr + ["E\t7\tc\tNat\t", "L\t5\tz", "E\t6\tS\t5", "E\t9\tP\td\t7\t6",
                  "K\tinduct\tNat\t\t6\t-\tp=0", "K\tdefn\tTop\t\t6\t9\tsafe", "W\twalked\t2"]
    lvl = hdr + ["L\t0\tz", "L\t9\ts\t0", "E\t1\tS\t9", "E\t2\tc\tNat\t", "E\t4\tP\td\t2\t1",
                 "K\tdefn\tTop\t\t1\t4\tsafe", "K\tinduct\tNat\t\t1\t-\tp=0", "W\twalked\t2"]
    bind = [x.replace("\tP\td\t", "\tP\ti\t") for x in base]  # same term, binder info implicit
    ren = hdr + ["L\t0\tz", "E\t1\tS\t0", "E\t2\tc\tNat2\t", "E\t4\tP\td\t2\t1",
                 "K\tdefn\tTop\t\t1\t4\tsafe", "K\tinduct\tNat2\t\t1\t-\tp=0", "W\twalked\t2"]
    bad = hdr + ["L\t0\tz", "E\t1\tFVAR", "K\tdefn\tTop\t\t1\t1\tsafe", "X\tGone", "Q\tLemma", "W\twalked\t1"]
    rec1 = hdr + ["L\t0\tz", "E\t1\tS\t0", "E\t2\tb\t0", "E\t3\tb\t1",
                  "K\trec\tR\t\t1\t-\tp=0", "R\tR\tC\t0\t2", "W\twalked\t1"]
    rec2 = hdr + ["L\t0\tz", "E\t1\tS\t0", "E\t2\tb\t0", "E\t3\tb\t1",
                  "K\trec\tR\t\t1\t-\tp=0", "R\tR\tC\t0\t3", "W\twalked\t1"]
    files = {}
    for n, ls in (("base", base), ("perm", perm), ("lvl", lvl), ("bind", bind), ("ren", ren), ("bad", bad),
                  ("rec1", rec1), ("rec2", rec2)):
        files[n] = tmp / f"{n}.tsv"
        _write(files[n], ls)
    E = {n: Export(p) for n, p in files.items()}
    check("node numbering and order do not change a hash", E["base"].consts == E["perm"].consts)
    check("a universe level change changes the hash", E["base"].consts["Top"] != E["lvl"].consts["Top"])
    check("a binder info change changes the hash", E["base"].consts["Top"] != E["bind"].consts["Top"])
    uu, uw = tmp / "uu.tsv", tmp / "uw.tsv"
    _write(uu, base[:2] + ["U	Top	u"] + base[2:])
    _write(uw, base[:2] + ["U	Top	w"] + base[2:])
    check("universe-param names on U lines are not hashed", Export(uu).consts == Export(uw).consts == E["base"].consts)
    d = diff(E["base"], E["ren"], "Top", "Top")
    check("a renamed referenced constant: Top differing, Nat only_a, Nat2 only_b",
          d["differing"] == ["Top"] and d["only_a"] == ["Nat"] and d["only_b"] == ["Nat2"])
    check("renamed constant with equal content has equal hash",
          E["base"].consts["Nat"]["hash"] == E["ren"].consts["Nat2"]["hash"])
    check("FVAR flagged, X missing and Q proof-only read",
          E["bad"].bad_nodes and E["bad"].missing == ["Gone"] and E["bad"].proof_only == ["Lemma"])
    check("a recursor rule rhs change changes the recursor's hash", E["rec1"].consts["R"] != E["rec2"].consts["R"])
    check("empty diff on identical input", is_empty(diff(E["base"], E["perm"], "Top", "Top")))
    check("a diff with a bad node is never empty", not is_empty(diff(E["bad"], E["bad"], "Top", "Top")))
    wc = tmp / "wc.tsv"
    _write(wc, hdr + ["L\t0\tz", "E\t1\tS\t0", "K\taxiom\tA\t\t1\t-\t0", "W\twalked\t5"])
    check("a walk count that disagrees with the K lines is flagged", Export(wc).bad_nodes)
    t = apply_edits(TOY, TOY_PLANTS["c"]["edits"])
    check("toy plant edits apply exactly once each", "bound2" in t and all(
        apply_edits(TOY, p["edits"]) != TOY for p in TOY_PLANTS.values()))
    pl = planted({"differing": ["X", "Y"], "only_a": [], "only_b": ["Z"]},
                 {"differing": ["Y"], "only_a": [], "only_b": []})
    check("planted() removes the cross-toolchain reference diff", pl == {"differing": ["X"], "only_a": [],
                                                                         "only_b": ["Z"]})
    shutil.rmtree(tmp)
    n_ok = sum(1 for _, c in ok if c)
    print(f"{LABEL} unittest {n_ok}/{len(ok)}")
    return 0 if n_ok == len(ok) else 6


# ---------------------------------------------------------------- cli
def main(argv=None) -> int:
    for st in (sys.stdout, sys.stderr):
        st.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    c = sp.add_parser("compare")
    c.add_argument("--a", required=True)
    c.add_argument("--b", required=True)
    c.add_argument("--decl", required=True)
    c.add_argument("--decl-b")
    c.add_argument("--import", dest="import_a", action="append")
    c.add_argument("--import-b", dest="import_b", action="append")
    c.add_argument("--shadow-a", action="append")
    c.add_argument("--shadow-b", action="append")
    c.add_argument("--same-toolchain-ok", action="store_true")
    c.add_argument("--text-changed")
    c.add_argument("--out")
    c.add_argument("--label")
    s = sp.add_parser("self")
    s.add_argument("--a", required=True)
    s.add_argument("--decl", required=True)
    s.add_argument("--import", dest="import_a", action="append")
    s.add_argument("--out")
    t = sp.add_parser("selftest")
    t.add_argument("--tc-a", required=True)
    t.add_argument("--tc-b", required=True)
    t.add_argument("--out")
    sp.add_parser("unittest")
    a = ap.parse_args(argv)
    if a.cmd == "compare":
        if a.import_b is None:
            a.import_b = a.import_a
        return cmd_compare(a)
    return {"self": cmd_self, "selftest": cmd_selftest, "unittest": cmd_unittest}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
