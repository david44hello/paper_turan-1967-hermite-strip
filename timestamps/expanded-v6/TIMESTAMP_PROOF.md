# Cryptographic Timestamp Proof — paper_turan-1967-hermite-strip (expanded-v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_turan-1967-hermite-strip (expanded-v6)`
- **Proof Package Generated:** `2026-12-22 20:49:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8b8f1b6ce19d1423c1afc5db27ac64b0da4ca167ed42ee89226168a91d8ad7c7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:45 UTC** (signed by DigiCert, serial `0x86950F1AEEEF933CE126187502EFCF42`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf` | 851,535 | `1757aaf64ce6eb582fa0aa4fcb78a67d989dbbd407225387dd55360c1cae522f` |
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.tex` | 163,053 | `c4791bf31562b943edbaa7d40b461c826bf1368dab7495323542591225a5b86c` |
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v6_source.zip` | 125,030 | `fc2175b004cc385e9b31f52796b99008da1ac693333f03f01b88b5666263a146` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8b8f1b6ce19d1423c1afc5db27ac64b0da4ca167ed42ee89226168a91d8ad7c7`) at **`2026-12-22 20:49:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf.tsr` certifies `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf` (SHA-256 `1757aaf64ce6eb582fa0aa4fcb78a67d989dbbd407225387dd55360c1cae522f`) at **`2026-12-22 20:49:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8b8f1b6ce19d1423c1afc5db27ac64b0da4ca167ed42ee89226168a91d8ad7c7`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf.ots` certifies `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf` (SHA-256 `1757aaf64ce6eb582fa0aa4fcb78a67d989dbbd407225387dd55360c1cae522f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542639
- **GitHub:** https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/expanded-v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542639`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/expanded-v6`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_turan-1967-hermite-strip`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_turan-1967-hermite-strip (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf` and `Goel_Turan_1967_Hermite_strip_problem_expanded_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
