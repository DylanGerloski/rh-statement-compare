# Does the short RH library state the same theorem as the long one? (TRIAGE)

**Both short libraries state exactly Mathlib's `RiemannHypothesis` at their own pinned versions (identical as the
kernel reads it, over that statement's closure). Whether that statement means the same across the two Mathlib
versions is unresolved: the direct test (rebuilding the short library on the long one's Lean and Mathlib) failed at its first 20 modules; its first error is `toHasUniqueDiv`, one of 2 names on that line (with `toIsAddFG`) that have no source in the long library's Mathlib.**

The long library's statement has Mathlib's `RiemannHypothesis` constant at its head. Nothing here checks a proof, and
nothing here proves the Riemann Hypothesis. Each number below is read from the file named beside it. `MANIFEST.json`
has every file's sha256, and `RERUN.md` shows how to reproduce them.

## Earlier work
Christopher Pang's red-team ([Grativy6/rh_proof_redteam](https://github.com/Grativy6/rh_proof_redteam)) compared his own Lean corpus with the original long library on 24 November 2026: one frame lemma given the same claim, the same five-line proof shape and the same three axioms, checked by type ascription, definitional equality and `collectAxioms`, plus a toolchain-upgrade run of his corpus ([receipt](https://github.com/Grativy6/rh_proof_redteam/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/2026-11-24-lean-check-comparison.md)). His experiment of 25 November 2026 in the same repository ([apci-comparator](https://github.com/Grativy6/rh_proof_redteam/tree/61deb690b00cf7138deed8ab2b2dc1de84a7026b/receipt-archives/apci-comparator)) tested whether a submission can keep a theorem's name and visible type while changing a definition it depends on, using Lean's Comparator (`lake comparator`) at one pin (Lean 4.36.0, one Mathlib), with `RiemannHypothesis`-shaped targets; it checks the statement's transitive dependencies between the two exports, and found no bypass. A separate public replay ([someniceguy86/public-rh-comparator-replay](https://github.com/someniceguy86/public-rh-comparator-replay), 29 November 2026) runs `lake comparator` on the short library's own statement in one environment.

What this package adds: the same walk across two pins, each library at its own Mathlib and Lean. It hashes every kernel declaration in the statement's closure (theorem proofs skipped), lists every differing declaration rather than stopping at a mismatch, and attributes each one to the Mathlib or Lean-core version each side pins.

## The test
`tool/kcompare.py` exports every kernel declaration in a theorem's closure from each project, using that project's own
Lean and Mathlib. It hashes each declaration's type and value, but not the proofs of theorems, and compares the
hashes by name. `tool/README.md` defines the hash. Planted changes check that the walker catches what it should:
`run/plants_short_a/`, `run/plants_short_b/` all caught, and the toy selftest is
`run/selftest/`. "The statement's closure" below means every kernel declaration reachable from Mathlib's
`RiemannHypothesis`, under the Mathlib module that declares it: types, and the values of definitions, never proofs.
For each short library, the walk from its own top theorem gives a table byte-equal to that walk
(`run/rootcheck_short_a/`, `run/rootcheck_short_b/`).

## What it found
- **LONG vs SHORT_A** (`run/compare_long_short_a/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_A 187, missing 0 / 0. Both sides state Mathlib's own RiemannHypothesis, so the only thing that can differ in its closure is Mathlib and Lean core at each side's pinned versions; every difference found is there (Mathlib 0df444a360 against 56a005855e, Lean core v4.33.1 against v4.35.0) (counts by package: `run/compare_long_short_a/attrib.json`).
  - The long library's top theorem is never built, so LONG is identified by two other checks. First, its theorem statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` constant at its head, at commit 40e56bab02 under Lean 819816b2e0; the same check on a deliberately altered copy saw the change (`evidence/long_iia_summary.json`: PASS, PASS). Second, a text search of all 175187 files at that commit for any other definition the name could resolve to: 1966 hits in 1128 files, 89 kept after dropping local and tactic uses (`evidence/long_census.json`). Each kept line is one of three kinds (46 uses of the name or declarations with other names, 38 namespace exports, 5 tactic macros). None of these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each line against its kind, are in `checks/census_kept.json`. The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's `Statements` module, as an extra check: `run/rootcheck_long/`. Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from strings inside an elaborator. Only building and walking the long library's whole top module would close that.
- **LONG vs SHORT_B** (`run/compare_long_short_b/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_B 187, missing 0 / 0. Both sides state Mathlib's own RiemannHypothesis, so the only thing that can differ in its closure is Mathlib and Lean core at each side's pinned versions; every difference found is there (Mathlib 0df444a360 against 56a005855e, Lean core v4.33.1 against v4.35.0) (counts by package: `run/compare_long_short_b/attrib.json`).
  - The long library's top theorem is never built, so LONG is identified by two other checks. First, its theorem statement, elaborated under its own Lean, has Mathlib's `RiemannHypothesis` constant at its head, at commit 40e56bab02 under Lean 819816b2e0; the same check on a deliberately altered copy saw the change (`evidence/long_iia_summary.json`: PASS, PASS). Second, a text search of all 175187 files at that commit for any other definition the name could resolve to: 1966 hits in 1128 files, 89 kept after dropping local and tactic uses (`evidence/long_census.json`). Each kept line is one of three kinds (46 uses of the name or declarations with other names, 38 namespace exports, 5 tactic macros). None of these kinds can change what RiemannHypothesis resolves to; the reasons, and a check of each line against its kind, are in `checks/census_kept.json`. The walk from Mathlib's `RiemannHypothesis` is also compared with the walk from the long library's `Statements` module, as an extra check: `run/rootcheck_long/`. Limit: these two checks do not exclude a definition the text search cannot see, such as a name built from strings inside an elaborator. Only building and walking the long library's whole top module would close that.
- **SHORT_B vs SHORT_A** (`run/compare_short_b_short_a/diff.json`): walked 5376 / 5376; identical 5376, differing 0, only SHORT_B 0, only SHORT_A 0, missing 0 / 0. Identical as the KERNEL reads them over the closure of Mathlib's RiemannHypothesis. That closure holds no module of grh or grh-compact by construction, since the statement is Mathlib's and proofs are skipped.

Every package of every side sits at its lake-manifest commit with a clean tree, and each search path has one holder
for each top-level name (`checks/structural.json`, holds: True).

The two sides use different Lean and Mathlib versions. So "differs" above means the Mathlib and Lean core that each
library is pinned to, not anything the libraries themselves define.

## What it takes
The direct test is to rebuild the short library on the long library's exact Lean and Mathlib pins, then compare in one
environment. It was run: `evidence/d_summary.json` reads **NOT ESTABLISHED IN ONE ENVIRONMENT**. It stopped while building the first 20 of the short library's own modules, after 476.4 cpu-s. The first error (`evidence/d_first20_modules.log`):

    error: src/Lib/General/LinearAlgebra/Base.lean:21:34: Unknown constant `IsAffineAddMonoid.toHasUniqueDiv`

The short library names a Mathlib constant that does not exist at the long library's Mathlib pin, so it does not build there unedited. That error is only the first. The same line, src/Lib/General/LinearAlgebra/Base.lean:21, names 2 constants with no source in the long library's Mathlib: `IsAffineAddMonoid.toHasUniqueDiv`, `IsAffineAddMonoid.toIsAddFG` (`checks/d_names.json`, a text search of each side's Mathlib). Building it would take a source edit to more than one name, and its size has not been measured. It is not a one-line fix.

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
