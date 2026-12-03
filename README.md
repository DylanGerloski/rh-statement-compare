# Does the short RH library state the same theorem as the long one? (TRIAGE)

**The short library has never been machine-checked to state the same theorem as the long one.** This package holds
the test, what the test found, and what it would take to finish it. It does not check any proof, it is not new
mathematics, and nothing here proves the Riemann Hypothesis.

Each number below is read from the file named beside it. `MANIFEST.json` has every file's sha256, and `RERUN.md`
shows how to reproduce them.

## The test
`tool/kcompare.py` exports every kernel declaration in a theorem's closure from each project, using that project's own
Lean and Mathlib. It hashes each declaration's type and value, but not the proofs of theorems, and compares the
hashes by name. `tool/README.md` defines the hash. Planted changes check that the walker catches what it should:
`run/plants_short_a/`, `run/plants_short_b/` all caught, and the toy selftest is
`run/selftest/`. R0 is Mathlib's `RiemannHypothesis` under its own module. A rootcheck shows that each short library's
top theorem walks exactly R0's table (`run/rootcheck_short_a/`, `run/rootcheck_short_b/`).

## What it found
- **LONG vs SHORT_A** (`run/compare_long_short_a/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_A 187, missing 0 / 0. Every difference in R0's closure lies in Mathlib at each side's manifest rev (0df444a360 against 56a005855e) or in Lean core at each side's toolchain (v4.33.1 against v4.35.0); none lies in either project's own modules. (counts by package: `run/compare_long_short_a/attrib.json`).
  - LONG is established by (ii-a) and (ii-b), not by its top theorem (Architect 11f). (ii-a) `evidence/long_iia_summary.json`: ii_a PASS, ii_c PASS, head `RiemannHypothesis` at 40e56bab02 under Lean 819816b2e0. (ii-b) `evidence/long_census.json`: 175187 files at 40e56bab02, 1966 hits in 1128 files, 89 kept (AMENDMENT 11f (ii-b), 11g pre-filter). R0 against `Statements` on LONG, an extra stage and not a page check: `run/rootcheck_long/`. L: (ii) does not exclude a shadowing route the census cannot see, e.g. a name built from strings inside an elaborator; only (i), the full Main root, closes that.
- **LONG vs SHORT_B** (`run/compare_long_short_b/diff.json`): walked 5327 / 5376; identical 4471, differing 718, only LONG 138, only SHORT_B 187, missing 0 / 0. Every difference in R0's closure lies in Mathlib at each side's manifest rev (0df444a360 against 56a005855e) or in Lean core at each side's toolchain (v4.33.1 against v4.35.0); none lies in either project's own modules. (counts by package: `run/compare_long_short_b/attrib.json`).
  - LONG is established by (ii-a) and (ii-b), not by its top theorem (Architect 11f). (ii-a) `evidence/long_iia_summary.json`: ii_a PASS, ii_c PASS, head `RiemannHypothesis` at 40e56bab02 under Lean 819816b2e0. (ii-b) `evidence/long_census.json`: 175187 files at 40e56bab02, 1966 hits in 1128 files, 89 kept (AMENDMENT 11f (ii-b), 11g pre-filter). R0 against `Statements` on LONG, an extra stage and not a page check: `run/rootcheck_long/`. L: (ii) does not exclude a shadowing route the census cannot see, e.g. a name built from strings inside an elaborator; only (i), the full Main root, closes that.
- **SHORT_B vs SHORT_A** (`run/compare_short_b_short_a/diff.json`): walked 5376 / 5376; identical 5376, differing 0, only SHORT_B 0, only SHORT_A 0, missing 0 / 0. Identical as the KERNEL reads them over the closure of Mathlib's RiemannHypothesis; no grh or grh-compact module is in it.

Every package of every side sits at its lake-manifest commit with a clean tree, and each search path has one holder
for each top-level name (`checks/structural.json`, holds: True).

The two sides use different Lean and Mathlib versions. So "differs" above means the Mathlib and Lean core that each
library is pinned to, not anything the libraries themselves define.

## What it takes
The direct test is to rebuild the short library on the long library's exact Lean and Mathlib pins, then compare in one
environment. It was run: `evidence/d_summary.json` reads **NOT ESTABLISHED IN ONE ENVIRONMENT**, stopped at stage `cheap20` after 476.4 cpu-s. The first error (`evidence/d_cheap20.log`):

    error: src/Lib/General/LinearAlgebra/Base.lean:21:34: Unknown constant `IsAffineAddMonoid.toHasUniqueDiv`

The short library names a Mathlib constant that does not exist at the long library's Mathlib pin, so it does not build there unedited. That error is only the first. The same line, src/Lib/General/LinearAlgebra/Base.lean:21, names 2 constants with no source in the long library's Mathlib: `IsAffineAddMonoid.toHasUniqueDiv`, `IsAffineAddMonoid.toIsAddFG` (`checks/d_names.json`, a text search of each side's Mathlib). Building it would take a source edit to more than one name, and its size has not been measured. It is not a one-line fix.

Two routes are left, and neither has been run. Each one tests a different library from the one asked about:
- edit the short library until it builds on the long library's Mathlib; or
- move the long library to the short library's Mathlib.

Either one ends with a single compare of the two top theorems, under one toolchain.

## Limits
- Proofs are not compared; theorem values are skipped by design.
- Every compare walks R0's closure. No module of either library is in it.
- The short trees were built from CRLF sources (`MANIFEST.json` `line_endings`; `RERUN.md` step 1).
- Pin checks: SHORT_A: 807 of 807 files at 72fead102f:grh-compact equal up to CRLF->LF, 1 only on disk and in no lean_lib (`evidence/shorta_pin.json`); SHORT_B: 818 of 818 files at 72fead102f:grh equal up to CRLF->LF, 0 only on disk and in no lean_lib (`evidence/shortb_pin.json`).
- Everything here is TRIAGE until an independent rerun.
