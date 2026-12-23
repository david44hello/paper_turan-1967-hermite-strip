# Turán's Hermite strip problem (1967) is resolved: the sharp half-width is 0.90366...

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v7  
**Permanent record:** https://mathpreprints.org/UCEHU.PJOCK  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24547227](https://doi.org/10.5281/zenodo.24547227)  
**Preprint (Zenodo, v7):** [https://doi.org/10.5281/zenodo.25549379](https://doi.org/10.5281/zenodo.25549379)  
**Preprint (Zenodo, v6):** [https://doi.org/10.5281/zenodo.25534038](https://doi.org/10.5281/zenodo.25534038)  
**Preprint (Zenodo, v5.52):** [https://doi.org/10.5281/zenodo.25464650](https://doi.org/10.5281/zenodo.25464650)  
**Prior Zenodo Editions:** [v5.51](https://doi.org/10.5281/zenodo.24837626) · [v5.40](https://doi.org/10.5281/zenodo.24547228)  
**Expanded version (with further results), v7:** [https://hexagonmath.org/2611.01105](https://hexagonmath.org/2611.01105) · [https://mathpreprints.org/GWKSS.CKZRP](https://mathpreprints.org/GWKSS.CKZRP) · [https://doi.org/10.5281/zenodo.25549689](https://doi.org/10.5281/zenodo.25549689)  
**Proof Records Supplement:** [https://doi.org/10.5281/zenodo.24547213](https://doi.org/10.5281/zenodo.24547213)  
**Lean 4 Formalization (tag `v5.41`, 342 selected statements):** [https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean](https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean)  
**Palomar Registration (Theorem 1's 3 statements on tag `v5.41`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/main/timestamps](https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/main/timestamps)

## Summary

Turán asked whether a single strip |Im z| <= c contains a zero of every polynomial 1 + 2z + a H_n(z) + b H_m(z), where H_j is the j-th Hermite polynomial (normalized by H_1(z) = 2z), 2 <= n < m, and a, b are arbitrary complex numbers. We prove that such a strip exists and determine its least half-width, (sqrt(3)/2) cosh(log(1 + sqrt(2))/3) = 0.903669747226..., attained only by two conjugate extremal cubics, and show that every pair (n, m) other than (2, 3) has a zero in the open strip |Im z| < 9/10.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-28-000091` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000091&version=1 registers 3 selected statements, for Theorem 1, on tag https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v5.41/lean ). 322 of 342 checked statements are proved unconditionally (including the two extremal cubics, the failure of every smaller half-width, Proposition 3, and single proof steps stated from facts that are proved in the same Lean files), and 20 (including the closed strip and the list of extremal polynomials in Theorem 1, Proposition 2, and Lemmas 8 and 10) are proved from computer certificates (four for Theorem 1 and Proposition 2, the trinomial one for Lemmas 8 and 10), stated for every point of the boxes (circle certificates: as linear inequalities without a solution, transfer certificates: as a consequence of the checked inequalities) that the programs in the supplement check in exact arithmetic, and passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Contents

- `paper/Goel_Turan_1967_Hermite_strip_problem_resolved_v7.pdf` — Focused preprint (v7, 30 pages).
- `paper/Goel_Turan_1967_Hermite_strip_problem_resolved_v7.tex` and `paper/figures/` — Complete LaTeX source and figures.
- `paper/expanded/` — Expanded version (v7, 41 pages): `Goel_Turan_1967_Hermite_strip_problem_expanded_v7.pdf` and its LaTeX source `Goel_Turan_1967_Hermite_strip_problem_expanded_v7.tex`. The Lean statements do not cover its Section 5 and Appendices A.5 and B.
- `lean/` — Lean 4 formalization and certificate assumptions (unchanged from tag `v5.41`; see `lean/README.md` for verification instructions).
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (unchanged from tag `v5.41`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v5.52`** — [`timestamps/v5.52/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v5.52/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5.52/SHA256SUMS.txt`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v5.52/SHA256SUMS.txt) (409 files: PDF, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 22:13:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:09:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/v7/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:26:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`expanded-v6`** — [`timestamps/expanded-v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/expanded-v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/expanded-v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`expanded-v7`** — [`timestamps/expanded-v7/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/expanded-v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v7/SHA256SUMS.txt`](https://github.com/david44hello/paper_turan-1967-hermite-strip/blob/main/timestamps/expanded-v7/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:51:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
