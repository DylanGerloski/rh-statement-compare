# Do the two short RH libraries in grh-lean state the same theorem as the long one? (TRIAGE)

**Both short libraries, grh-compact (SHORT_A) and grh (SHORT_B), state exactly Mathlib's `RiemannHypothesis` at their own pinned versions (identical as the
kernel reads it, over that statement's closure). Whether that statement means the same across the two Mathlib
versions is unresolved: the direct test (rebuilding grh-compact, SHORT_A, on the long library's Lean and Mathlib) stopped while building its first 20 modules; its first error is `toHasUniqueDiv`, one of 2 names on that line (with `toIsAddFG`) that have no source in the long library's Mathlib.**

The libraries, as pinned in `pins.json`: LONG is [homeowmorphism/riemann-hypothesis-original](https://github.com/homeowmorphism/riemann-hypothesis-original/tree/40e56bab026552e089d7afcfeff08d2defb9c005) at commit 40e56bab02; SHORT_A is [lsernau/grh-lean, project grh-compact](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) at commit 72fead102f; SHORT_B is [lsernau/grh-lean, project grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) at commit 72fead102f. Every file here names them by those roles.

The long library's statement has Mathlib's `RiemannHypothesis` constant at its head. Nothing here checks a proof, and
nothing here proves the Riemann Hypothesis. Each number below is read from the file named beside it. `MANIFEST.json`
has every file's sha256, and `RERUN.md` shows how to reproduce them. TRIAGE, on every file, means these results have
not yet been reproduced by an independent rerun. The tool sources in `tool/` keep the internal labels of the team that
wrote them (record numbers in comments and help text); they are left as run, because the rerun checks their sha256.

## Earlier work
Christopher Pang's red-team ([Grativy6/rh_proof_redteam](https://github.com/Grativy6/rh_proof_redteam)) compared, in a receipt dated 24 November 2026, his own Lean corpus with the original release of the long library; this package does not check that his copy is the commit LONG pins. For one lemma, his copy and the original had the same claim, the same five-line proof shape and the same three axioms (propext, Classical.choice, Quot.sound), checked by type ascription, definitional equality and `collectAxioms`, plus a toolchain-upgrade run of his corpus ([receipt](https://github.com/Grativy6/rh_proof_redteam/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/2026-11-24-lean-check-comparison.md)). His experiment of 25 November 2026 in the same repository ([comparator experiment](https://github.com/Grativy6/rh_proof_redteam/tree/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/apci-comparator)) tested whether a submission can keep a theorem's name and visible type while changing a definition it depends on, using Lean's Comparator (`lake comparator`) at one pin (Lean 4.36.0, one Mathlib), with `RiemannHypothesis`-shaped targets; it checks the statement's transitive dependencies between the two exports, and found no bypass. A separate public replay ([someniceguy86/public-rh-comparator-replay](https://github.com/someniceguy86/public-rh-comparator-replay), 29 November 2026) runs `lake comparator` in one environment on grh-compact (SHORT_A) at lsernau/grh-lean commit 72fead102f, with roots `riemannHypothesis` and `riemannZeta_eq_zero_re`, under Lean v4.35.0, as its workflow file `.github/workflows/rh-replay.yml` shows.

Beyond those runs, this package walks the statement's dependencies across two pins, each library at its own Mathlib and Lean. It hashes every kernel declaration in the statement's closure (theorem proofs skipped), lists every differing declaration rather than stopping at the first mismatch, as `lake comparator` does ([Compare.lean line 55 at Lean v4.35.0](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Check/Compare.lean#L55)), and attributes each one to the Mathlib or Lean-core version each side pins.

## The test
`tool/kcompare.py` exports every kernel declaration in a theorem's closure from each project, using that project's own
Lean and Mathlib. It hashes each declaration's type and value, but not the proofs of theorems, and compares the
hashes by name. `tool/README.md` defines the hash. Planted changes check that the walker catches what it should:
`run/plants_short_a/`, `run/plants_short_b/` all caught, and the toy selftest is
`run/selftest/`. "The statement's closure" below means every kernel declaration reachable from Mathlib's
`RiemannHypothesis`, under the Mathlib module that declares it: types, and the values of definitions, never proofs.
For each short library, the walk from its own top theorem gives a table byte-equal to the walk from Mathlib's
`RiemannHypothesis`
(`run/rootcheck_short_a/`, `run/rootcheck_short_b/`).

## What it found
- **LONG vs SHORT_A** (`run/compare_long_short_a/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_A 187, missing 0 / 0. Both sides state Mathlib's own RiemannHypothesis, so the only thing that can differ in its closure is Mathlib and Lean core at each side's pinned versions; every difference found is there (Mathlib 0df444a360 against 56a005855e, Lean core v4.33.1 against v4.35.0, as recorded in `run/compare_long_short_a/manifest.json`; library pins in `pins.json`) (counts by package: `run/compare_long_short_a/attrib.json`).
  - The long library's top theorem, `riemannHypothesis` (src/Main.lean:4, a line listed in `checks/census_kept.json`), is never built, so LONG is identified by two other checks. First, the head check: its theorem statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` constant at its head, at commit 40e56bab02 under Lean v4.33.1 (githash 819816b2e0; the pairing is side a's `lean_toolchain` and `lean_githash` in `run/compare_long_short_a/manifest.json`), and the same check on a deliberately altered copy saw the change (`evidence/long_iia_summary.json`, the head check's summary: head check PASS, altered copy PASS). Second, a text search of all 175187 files at that commit for any other definition the name could resolve to: 1966 hits in 1128 files, 89 kept after dropping local and tactic uses (`evidence/long_census.json`). Each kept line is one of three kinds (46 lines that use the name RiemannHypothesis, some of them declaring theorems with other names such as riemannHypothesis; 38 namespace exports; 5 tactic macros). None of these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each line against its kind, are in `checks/census_kept.json`. The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's `Statements` module, as an extra check: `run/rootcheck_long/`. Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from strings inside an elaborator. Only building and walking the long library's whole top module would close that.
- **LONG vs SHORT_B** (`run/compare_long_short_b/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_B 187, missing 0 / 0. Both sides state Mathlib's own RiemannHypothesis, so the only thing that can differ in its closure is Mathlib and Lean core at each side's pinned versions; every difference found is there (Mathlib 0df444a360 against 56a005855e, Lean core v4.33.1 against v4.35.0, as recorded in `run/compare_long_short_b/manifest.json`; library pins in `pins.json`) (counts by package: `run/compare_long_short_b/attrib.json`).
  - The long library's top theorem, `riemannHypothesis` (src/Main.lean:4, a line listed in `checks/census_kept.json`), is never built, so LONG is identified by two other checks. First, the head check: its theorem statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` constant at its head, at commit 40e56bab02 under Lean v4.33.1 (githash 819816b2e0; the pairing is side a's `lean_toolchain` and `lean_githash` in `run/compare_long_short_a/manifest.json`), and the same check on a deliberately altered copy saw the change (`evidence/long_iia_summary.json`, the head check's summary: head check PASS, altered copy PASS). Second, a text search of all 175187 files at that commit for any other definition the name could resolve to: 1966 hits in 1128 files, 89 kept after dropping local and tactic uses (`evidence/long_census.json`). Each kept line is one of three kinds (46 lines that use the name RiemannHypothesis, some of them declaring theorems with other names such as riemannHypothesis; 38 namespace exports; 5 tactic macros). None of these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each line against its kind, are in `checks/census_kept.json`. The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's `Statements` module, as an extra check: `run/rootcheck_long/`. Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from strings inside an elaborator. Only building and walking the long library's whole top module would close that.
  - These counts equal LONG vs SHORT_A's by construction, not as a second finding: SHORT_B and SHORT_A are the same commit (`pins.json`) on the same Lean and Mathlib (`run/compare_short_b_short_a/manifest.json`).
- **SHORT_B vs SHORT_A** (`run/compare_short_b_short_a/diff.json`): walked 5376 / 5376; identical 5376, differing 0, only SHORT_B 0, only SHORT_A 0, missing 0 / 0. Identical as the KERNEL reads them over the closure of Mathlib's RiemannHypothesis. That closure holds no module of grh or grh-compact by construction, since the statement is Mathlib's and proofs are skipped.
  - This line is a control, not a finding. Both short libraries are the same commit of lsernau/grh-lean (72fead102f, `pins.json`), on the same Lean (v4.35.0) and the same Mathlib (56a005855e) (`run/compare_short_b_short_a/manifest.json`), so 5376 of 5376 identical is expected. It shows the tool reports no difference where none can exist.

Every package of every side sits at its lake-manifest commit with a clean tree, and each search path has one holder
for each top-level name (`checks/structural.json`, holds: True).

The two sides use different Lean and Mathlib versions. So "differs" above means the Mathlib and Lean core that each
library is pinned to, not anything the libraries themselves define.

## What it takes
The direct test is to rebuild the short library on the long library's exact Lean and Mathlib pins, then compare in one
environment. It was run: `evidence/d_summary.json` reads **NOT ESTABLISHED IN ONE ENVIRONMENT**. It stopped while building the first 20 of grh-compact's own modules, after 476.4 cpu-s. The first error (`evidence/d_first20_modules.log`; `d_` in file names is the tool's label for the direct test):

    error: src/Lib/General/LinearAlgebra/Base.lean:21:34: Unknown constant `IsAffineAddMonoid.toHasUniqueDiv`

grh-compact names a Mathlib constant that does not exist at the long library's Mathlib pin, so it does not build there unedited. That error is only the first. The same line, src/Lib/General/LinearAlgebra/Base.lean:21, names 2 constants with no source in the long library's Mathlib: `IsAffineAddMonoid.toHasUniqueDiv`, `IsAffineAddMonoid.toIsAddFG` (`checks/d_names.json`, a text search of each side's Mathlib). So building grh-compact there needs at least those 2 names changed in its source; how many other edits it needs has not been measured.

Two routes are left, and neither has been run. Each one tests a different library from the one asked about:
- edit the short library until it builds on the long library's Mathlib; or
- move the long library to the short library's Mathlib.

Either one ends with a single compare of the two top theorems, under one toolchain.

## Limits
- Proofs are not compared; theorem values are skipped by design.
- Every compare walks the statement's closure, which by construction holds no module of either library. The compares
  test what each library's pinned Mathlib and Lean make that statement, not the libraries' own code.
- The short trees were built from CRLF sources (`MANIFEST.json` `line_endings`; `RERUN.md` step 1).
- Pin checks: SHORT_A: 807 of 807 files at 72fead102f:grh-compact equal up to CRLF->LF, 1 only on disk and in no lean_lib (`evidence/shorta_pin.json`); SHORT_B: 818 of 818 files at 72fead102f:grh equal up to CRLF->LF, 0 only on disk and in no lean_lib (`evidence/shortb_pin.json`).
- Everything here is TRIAGE until an independent rerun.
