# Rerun (TRIAGE)

Every pin is in `pins.json`. Every file's sha256 is in `MANIFEST.json`. `python <TOOL>/package.py check .` re-checks them.
Paths in every record are written as role placeholders. Each one must point at:
- `<LONG>`: the LONG lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build` of the modules its roots import).
- `<SHORT_A>`: the SHORT_A lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build` of the modules its roots import).
- `<SHORT_B>`: the SHORT_B lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build` of the modules its roots import).
- `<TOOL>`: this package's `tool/` folder.
- `<RUN>`: an empty directory for the rerun's outputs.
- `<ELAN>`: elan's home. elan must provide the toolchain each project names in its `lean-toolchain`
  (LONG leanprover/lean4:v4.33.1, SHORT_A leanprover/lean4:v4.35.0, SHORT_B leanprover/lean4:v4.35.0). A toolchain is identified by its name and the Lean githash that each export prints, never by its path.
  `--tc-a`/`--tc-b` below are not those: they name the toy selftest's two toolchains (here
  {"a": "leanprover/lean4:v4.35.0", "b": "leanprover/lean4:v4.33.1"}).

LONG is established by (ii-a) and (ii-b), not by its top theorem (Architect 11f). (ii-a) `evidence/long_iia_summary.json`: ii_a PASS, ii_c PASS, head `RiemannHypothesis` at 40e56bab02 under Lean 819816b2e0. (ii-b) `evidence/long_census.json`: 175187 files at 40e56bab02, 1966 hits in 1128 files, 89 kept (AMENDMENT 11f (ii-b), 11g pre-filter). R0 against `Statements` on LONG, an extra stage and not a page check: `run/rootcheck_long/`. L: (ii) does not exclude a shadowing route the census cannot see, e.g. a name built from strings inside an elaborator; only (i), the full Main root, closes that.

1. Set up each project above. LONG builds `Statements` only, because its `Main` is about 175k modules.
   Clone with `git -c core.autocrlf=false clone ...` so the sources are the commit's own bytes (LF). The packaged run
   was built on Windows with core.autocrlf=true; each project's own files' line endings are in `MANIFEST.json`
   `line_endings` (LONG LF, SHORT_A CRLF, SHORT_B CRLF). To reproduce that
   build exactly, clone with core.autocrlf=true instead. CR changes a kernel term only inside a multi-line string
   literal. R0's closure is drawn from Mathlib, the packages Mathlib depends on, and Lean core. Every package's oleans
   are fetched by `lake exe cache get`, and core comes with elan's toolchain, so no R0 verdict depends on any source's
   line endings (Architect 11n (L)). `line_endings` in MANIFEST.json counts each project's own files, not
   .lake/packages.
   Pin checks of a CRLF tree read "equal to the commit's blobs up to CRLF->LF", never byte-equal.
   Pin checks (Architect 11p):
   - `<SHORT_A>` against 72fead102f:grh-compact: 807 of 807 files in git equal up to CRLF->LF, 0 differ, 0 only in git, 1 only on disk (`evidence/shorta_pin.json`).
     Only on disk: `scripts/J2UsedDump.lean`, in no lean_lib (each lib: name, srcDir, roots and globs: Lib srcDir src ['Lib', 'Lib.+']; New srcDir src ['New', 'New.+']; Main srcDir src ['Statements', 'Main']; Challenge srcDir .. ['Challenge']), so no olean comes from it.
   - `<SHORT_B>` against 72fead102f:grh: 818 of 818 files in git equal up to CRLF->LF, 0 differ, 0 only in git, 0 only on disk (`evidence/shortb_pin.json`).
2. Run everything, in order. Each stage stops the chain on failure:

       python <TOOL>/rh_instance.py all --long <LONG> --short-a <SHORT_A> --short-b <SHORT_B> \
           --tc-a <toolchain A> --tc-b <toolchain B> --out <RUN>

3. Compare your `*.hashes.tsv` with `run/`. Each one is a sorted `name kind sha256` table over the closure.
   Equal tables mean equal kernel declarations under the hash defined in `tool/README.md`.

The packaged run started 20261203T112048Z. Its tool sha256 were {"kexport.lean": "71f61266eb15848f7e96eefea501c4b69dc80f0e48b9b62b44a04c33e288f95c", "kcompare.py": "4b118d92bf194263ddeb4f135629361f5debb5cb83fb55ea45342384bb94c52e", "rh_instance.py": "7003b4ef6c96053bdffb4a04b181ddbf8c35df0415cc627329f54bafb0e3bd18"}.
