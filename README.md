# Turán's Hermite strip problem (1967) is resolved: the sharp half-width is 0.90366...

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v5.52 (December 20, 2026; Lean wording standardized, mathematics and cited `v5.41` proof unchanged; `lean/` and `comparator/` unchanged from `v5.41`)  
**First Version:** November 17, 2026 (v5.40, November 26, 2026, 03:31 UTC; v5.51, December 4, 2026, 16:15 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24547227](https://doi.org/10.5281/zenodo.24547227)  
**Preprint (Zenodo, v5.52):** [https://doi.org/10.5281/zenodo.25464650](https://doi.org/10.5281/zenodo.25464650)  
**Prior Zenodo Editions:** [v5.51](https://doi.org/10.5281/zenodo.24837626) · [v5.40](https://doi.org/10.5281/zenodo.24547228)  
**Expanded Version (with further results):** [https://hexagonmath.org/2611.01105](https://hexagonmath.org/2611.01105) ([https://doi.org/10.5281/zenodo.24547221](https://doi.org/10.5281/zenodo.24547221))  
**Proof Records Supplement:** [https://doi.org/10.5281/zenodo.24547213](https://doi.org/10.5281/zenodo.24547213)  
**Lean 4 Formalization (tag `v5.41`, 342 selected statements):** [https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean](https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean)  
**Palomar Registration (Theorem 1's 3 statements on tag `v5.41`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/main/timestamps](https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/main/timestamps)

## Summary

Turán asked whether a single strip |Im z| <= c contains a zero of every polynomial 1 + 2z + a H_n(z) + b H_m(z), where H_j is the j-th Hermite polynomial (normalized by H_1(z) = 2z), 2 <= n < m, and a, b are arbitrary complex numbers. We prove that such a strip exists and determine its least half-width, (sqrt(3)/2) cosh(log(1 + sqrt(2))/3) = 0.903669747226..., attained only by two conjugate extremal cubics, and show that every pair (n, m) other than (2, 3) has a zero in the open strip |Im z| < 9/10.

## Lean 4 Formalization

These results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-28-000091 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1) for the main theorem's three statements.

- **Lean source (tag `v5.41`):** [tree/v5.41/lean](https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean)
- **Scope details:** The two extremal cubics, failure at every smaller half-width, and Proposition 3 are proved outright in Lean 4 using only Lean's three standard axioms (zero custom axioms); Lemmas 8 and 10 use the trinomial check `G1`; the all-degree closed-strip bound and extremizer classification in Theorem 1 and both bounds in Proposition 2 take all four computer-checked exact-arithmetic supplement certificates (`G1`, `MiddleChecks`, `F1`, and `E10`, archived in Zenodo supplement [10.5281/zenodo.24547213](https://doi.org/10.5281/zenodo.24547213) and `lean/checks/`, verified outside Lean) as explicit hypotheses. On tag `v5.41`, the Palomar registration covers Theorem 1's three statements (closed strip, sharpness, and extremizers), while the standalone `lake comparator` check using `nanoda 0.4.32` covers all 342 selected statements in the comparator roster.

## Contents

- `paper/Goel_Turan_1967_Hermite_strip_problem_resolved_v5.52.pdf` — Focused preprint (v5.52, 30 pages; mathematics unchanged from v5.51).
- `paper/Goel_Turan_1967_Hermite_strip_problem_resolved_v5.52.tex` and `paper/figures/` — Complete LaTeX source and figures.
- `lean/` — Lean 4 formalization and certificate assumptions (unchanged from tag `v5.41`; see `lean/README.md` for verification instructions).
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v5.41`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v5.52`** — [`timestamps/v5.52/TIMESTAMP_PROOF.md`](timestamps/v5.52/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5.52/SHA256SUMS.txt`](timestamps/v5.52/SHA256SUMS.txt) (409 files: PDF, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 22:13:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
