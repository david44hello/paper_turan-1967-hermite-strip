<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-28-000091](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature and named external computer checks (both listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered November 28, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_turan-1967-hermite-strip/
<!-- LIVE-LINKS-END -->

# Turán’s Hermite strip problem

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_turan-1967-hermite-strip).

Lean proves the sharp strip width and identifies the two extremal polynomials over all degrees, given four certificate inputs from the supplement. The common disk in Proposition 3, the cubic examples that establish sharpness, and the four written low-degree bounds have proofs from Lean’s standard axioms alone.

The [reading guide](WHAT_TO_READ.md) identifies the statements and their assumptions.

## How to verify

Install Git, Python 3 and elan. From the `lean/` directory of the checkout, run

```sh
./scripts/check.sh
```

The command builds the library, prints the type and axioms of each listed theorem, and compares the resulting claim audit with the files in the checkout.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
