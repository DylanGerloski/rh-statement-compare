# kcompare: compare two Lean projects' kernel declarations, by name (TRIAGE)

Given two built Lean 4 projects and a declaration, kcompare walks the closure of that declaration's
kernel terms on each side, hashes every constant in it, and diffs the hashes by name. The two sides may
use different Lean toolchains and Mathlib pins, so a `.olean` from one side never has to load in the other.

    python kcompare.py compare --a DIR --b DIR --decl NAME [--decl-b NAME] [--import MOD]... [--import-b MOD]...
    python kcompare.py self    --a DIR --decl NAME [--import MOD]...        # plant (f): two exports, same side
    python kcompare.py selftest --tc-a TOOLCHAIN --tc-b TOOLCHAIN          # toy plants a-g, u and v under two toolchains
    python kcompare.py unittest                                            # driver only, no Lean
    python rh_instance.py all --long DIR --short-a DIR [--short-b DIR] --tc-a TC --tc-b TC --long-iia FILE [--resume]

`--import` defaults to the one module in the project's source dir that declares the decl, and the tool
refuses when that is ambiguous. Every export runs `lake env lean --run kexport.lean` with the project as
cwd, so each side uses its own toolchain.

## What is hashed
`kexport.lean` writes each distinct level and Expr once, children before parents. `kcompare.py` takes a
Merkle sha256 over that table.
- **Included:** every ConstantInfo kind (defn, thm, opaque, axiom, quot, induct, ctor, rec) and its
  kind-specific fields: safety, the all block, ctors, nparams/nindices, rec rules with nfields and rhs,
  unsafe/refl flags. Also binder info, letE's nonDep flag, universe levels, the level-parameter count,
  literals, proj's structure name and index, and every referenced constant's name.
- **Excluded:** universe-parameter NAMES (each constant's params are renamed `#0`, `#1`, … by position
  before serializing, since the kernel instantiates them by position; the real names are written on an
  unhashed `U` line), binder names and mdata. The kernel binds by de Bruijn index and
  sees through mdata, and a hygienic binder name carries a module path and a macro counter. A constant's
  own name is also excluded, so a rename shows as one name on each side with equal hashes.
- **Never used:** pp output, and `Expr.hash` (it is only a bucket key).
- **Theorems:** a theorem's value, its proof, is never walked. Constants reached only through proofs are
  listed as proof-only and are not compared.
- **How a pass is worded:** "identical as the KERNEL reads them", never "as Lean reads them". The elaborator reads binder names, as in named arguments.

The walk follows each constant's type and value, an inductive's whole block, its ctors and recursor, a
recursor's rules, and the structure named in every proj. The walk count is printed by Lean and checked
again by the driver.

Each export's header is printed from inside Lean: Lean.githash, the version, the search path, each
import's resolved .olean, each package's manifest rev against its checked-out HEAD, and the root's kind,
type head and module. `compare` refuses when both githashes are equal unless `--same-toolchain-ok` is
given. A compare prints a verdict only when a selftest record under `selftest_records/` covers both
githashes with the same kexport.lean and kcompare.py sha256.

## Plants
A plant that is not caught means the walker is broken. The lettering:
- (a) a definition in the closure changed;
- (b) a definition outside the closure changed, which must not appear;
- (c) a closure constant renamed, which must show as one-side-only;
- (d) a new definition reached only through an instance;
- (e) a new definition reached only through an implicit argument;
- (f) a self-compare: 0 differing, 0 one-sided, equal walk counts;
- (g) a structure field's type changed;
- (u) a universe parameter renamed in a closure def and a closure structure (its ctor and recursor too), which must give an empty diff;
- (v) that def's body changed under the same type, which must differ.

The toy selftest builds a small project (`KToy`) for each plant under each toolchain. The RH instance
does not rebuild the real project. It compiles one plant module with the project's own lean into a
shadow directory, and the export puts that directory first on the search path (`kexport --shadow`).

## RH instance (rh_instance.py)
- **Small root R0** (the statement's closure): Mathlib's `RiemannHypothesis` under the module that declares it,
  `--import Mathlib.NumberTheory.LSeries.RiemannZeta --root RiemannHypothesis`.
- **Control z0:** RiemannZeta recompiled unchanged must diff empty against the real one.
- **Plants:** (a) and (c) patch RiemannZeta. (b), (d), (e) and (g) use a new module `KPlant` whose root
  `KPlant.wrap` contains RiemannHypothesis. (f) is a self-compare.
- **`rootcheck`:** R0's table must equal byte for byte the table under the top module (`--import Main`),
  with both walk counts. It also prints the top decl's type head from inside Lean. On SHORT this checks the
  library's own top theorem, and a CLOSED head stops the run. On LONG it is an extra stage (R0 against
  `Statements`), labelled so.
- **How LONG is identified.** LONG's top module is never built (it imports about 175k modules), and its
  `Statements` module holds no `riemannHypothesis`. LONG rests on two checks run beside this tool: its theorem
  statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` at its head (with a deliberately altered
  copy seen to change), and a text search of the whole commit for any other definition the name could resolve to.
  `all --long-iia FILE` takes the first check's summary. It passes only with both of its verdicts PASS, `rev` at
  LONG's pin, `runs.base.head_rc` 0, `head` RiemannHypothesis and `error` null. Otherwise the run stops LONG NOT
  ESTABLISHED. `--long-evidence FILE` (repeatable) carries the search's outputs and scripts into the package with
  their sha256.
- **LONG's tree** is checked at every start and resume. `src/Statements.lean` must hash to the 40e56bab blob, and
  every `Statements.olean` must be newer than it, so a plant left by a crashed altered-copy check refuses the run. The gate
  re-hashes the first check's two head logs against the summary's `log_sha256`, and carries them as evidence.
- **Every LONG compare is R0:** RiemannHypothesis's closure under the one-module root, on both sides.
- **`all --resume`** finishes a run in two parts (SHORT-A first, SHORT-B after it is built). It refuses a
  changed tool sha256 (kexport.lean, kcompare.py, rh_instance.py) or any changed argument except `--short-b`.

## Where a difference lives (attrib.py, kmodules.lean)
`python attrib.py COMPARE_DIR --a-dir PROJ_A --b-dir PROJ_B` runs `kmodules.lean` once per side (`lake env lean
--run`, cwd = that side's project, importing R0's module) over every name in the compare's differing and one-sided
lists. Each name gets its declaring module (`env.getModuleIdxFor?`) and that module's `findOLean` path, then a package:
the `.lake/packages/<pkg>/` segment, `core` for the toolchain's lib, or `PROJECT` for the side's own build. The
counts and every PROJECT / OTHER / NOT FOUND name go to `COMPARE_DIR/attrib.json`. A separate tool on purpose:
`rh_instance.py --resume` pins the shas of kexport, kcompare and rh_instance, and this one changes none of them.

`package.py build` also writes `checks/structural.json` (read-only: git and directory listings): every export's
H lines; for each side's lake-manifest package, HEAD = manifest rev and an empty
`git status --porcelain --untracked-files=no`; and for every page-check export's search path (rootcheck_, self_,
compare_), each top-level module name with the roots holding it. Plant exports are listed but are not a check: their
overlay is a second holder of Mathlib by design. `structural_holds` in MANIFEST.json is true only when
all of it holds. The README says where the differences lie only with
structural_holds true and attrib.json's per-name count beside them; otherwise "differs, not classed".

## Limits
- Both projects must already be built. kcompare never downloads a toolchain or Mathlib.
- The theorem value (the proof) is not compared, by design.
- Exports of large closures are run one at a time, to bound memory.

## Files
- `kexport.lean`: the Lean exporter.
- `kcompare.py`: the driver.
- `rh_instance.py`: the RH plants and run order.
- `package.py`: builds the repo-ready folder from one finished `all` run (`build --run OUT --out PKG`) and
  re-checks it (`check PKG`: every sha256, nothing unlisted, no home path or private token). It is built and
  checked locally.
- `selftest_records/`: passing selftests, committed.
- `out/` and `work/`: never committed.
