# Rerun (TRIAGE)

Every pin is in `pins.json`. Every file's sha256 is in `MANIFEST.json`. `python <TOOL>/package.py check .` re-checks them.
Paths in every record are written as role placeholders. Each one must point at:
- `<LONG>`: the LONG lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build Statements`; its top module `Main` is never built).
- `<SHORT_A>`: the SHORT_A lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build` of the modules its roots import).
- `<SHORT_B>`: the SHORT_B lake project, cloned at its commit in `pins.json`, then built or fetched (`lake exe cache get`, then `lake build` of the modules its roots import).
- `<TOOL>`: this package's `tool/` folder.
- `<RUN>`: an empty directory for the rerun's outputs.
- `<ELAN>`: elan's home. elan must provide the toolchain each project names in its `lean-toolchain`
  (LONG leanprover/lean4:v4.33.1, SHORT_A leanprover/lean4:v4.35.0, SHORT_B leanprover/lean4:v4.35.0; each read from that project's `lean-toolchain`, and recorded per compare in `run/compare_*/manifest.json`).
  A toolchain is identified by its name and the Lean githash that each export prints, never by its path.
  `--tc-a`/`--tc-b` below are not those: they name the toy selftest's two toolchains (here
  {"a": "leanprover/lean4:v4.35.0", "b": "leanprover/lean4:v4.33.1"}, from `run/all.json`).

The long library's top theorem, `riemannHypothesis` (src/Main.lean:4, a line listed in `checks/census_kept.json`), is never built, so LONG is identified by two other checks. First, the head check: its theorem statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` constant at its head, at commit 40e56bab02 under Lean v4.33.1 (githash 819816b2e0; the pairing is side a's `lean_toolchain` and `lean_githash` in `run/compare_long_short_a/manifest.json`), and the same check on a deliberately altered copy saw the change (`evidence/long_iia_summary.json`, the head check's summary: head check PASS, altered copy PASS). Second, a text search of all 175187 files at that commit for any other definition the name could resolve to: 1966 hits in 1128 files, 89 kept after dropping local and tactic uses (`evidence/long_census.json`). Each kept line is one of three kinds (46 lines that use the name RiemannHypothesis, some of them declaring theorems with other names such as riemannHypothesis; 38 namespace exports; 5 tactic macros). None of these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each line against its kind, are in `checks/census_kept.json`. The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's `Statements` module, as an extra check: `run/rootcheck_long/`. Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from strings inside an elaborator. Only building and walking the long library's whole top module would close that.

1. Set up each project above. LONG builds `Statements` only; its top module `Main` is never built.
   By default, clone with `git -c core.autocrlf=false clone ...` so the sources are the commit's own bytes (LF).
   The packaged run's short libraries were checked out with CRLF line endings instead. Each project's own files' line
   endings are in `MANIFEST.json`
   `line_endings` (LONG LF, SHORT_A CRLF, SHORT_B CRLF). LONG's own files are LF, so no CRLF
   conversion applied to them. To reproduce the packaged run's bytes exactly, clone the short libraries with
   core.autocrlf=true; the default above is for a rerun that wants the commit's own bytes. CR changes a kernel term only inside a
   multi-line string literal (Lean 4 behaviour, not tested here). The closure of Mathlib's `RiemannHypothesis` is drawn from Mathlib, the packages Mathlib depends on, and
   Lean core. If every package's oleans come from `lake exe cache get` and core comes with elan's toolchain, no verdict on
   that closure depends on any source's line endings. How the oleans came in the packaged run is not recorded in this
   package, so that conclusion holds only on this condition. `line_endings` in MANIFEST.json counts each
   project's own files, not .lake/packages.
   Pin checks of a CRLF tree read "equal to the commit's blobs up to CRLF->LF", never byte-equal.
   Pin checks:
   - `<SHORT_A>` against 72fead102f:grh-compact: 807 of 807 files in git equal up to CRLF->LF, 0 differ, 0 only in git, 1 only on disk (`evidence/shorta_pin.json`).
     Only on disk: `scripts/J2UsedDump.lean`, in no lean_lib (each lib: name, srcDir, roots and globs: Lib srcDir src ['Lib', 'Lib.+']; New srcDir src ['New', 'New.+']; Main srcDir src ['Statements', 'Main']; Challenge srcDir .. ['Challenge']), so no olean comes from it (`evidence/shorta_pin.json`).
   - `<SHORT_B>` against 72fead102f:grh: 818 of 818 files in git equal up to CRLF->LF, 0 differ, 0 only in git, 0 only on disk (`evidence/shortb_pin.json`).
2. Run everything, in order. Each stage stops the chain on failure:

       python <TOOL>/rh_instance.py all --long <LONG> --short-a <SHORT_A> --short-b <SHORT_B> \
           --tc-a <toolchain A> --tc-b <toolchain B> \
           --long-iia evidence/long_iia_summary.json \
           --long-evidence evidence/long_census.json --long-evidence evidence/long_census_plants.json \
           --out <RUN>

   `--long-iia` is required: it is the head check's summary for LONG (described above), and without it the chain
   stops with LONG not established. `--long-evidence` carries the text-search records into the run with their
   sha256: `long_census.json` is the search itself, and `long_census_plants.json` is its control, the same search
   run with two planted lines it had to keep (an export and a macro_rules line; both are in that file, and both were kept). Both paths are relative to this package's root, so run the command from there.

3. Compare your `*.hashes.tsv` with `run/`. Each one is a sorted `name kind sha256` table over the closure.
   Equal tables mean equal kernel declarations under the hash defined in `tool/README.md`.

The packaged run started 20261203T112048Z (`run/all.json` `started`). Its tool sha256 were {"kexport.lean": "71f61266eb15848f7e96eefea501c4b69dc80f0e48b9b62b44a04c33e288f95c", "kcompare.py": "4b118d92bf194263ddeb4f135629361f5debb5cb83fb55ea45342384bb94c52e", "rh_instance.py": "7003b4ef6c96053bdffb4a04b181ddbf8c35df0415cc627329f54bafb0e3bd18"}.
