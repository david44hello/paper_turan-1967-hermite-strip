# Cryptographic Timestamp Proof — paper_turan-1967-hermite-strip (expanded-v7)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_turan-1967-hermite-strip (expanded-v7)`
- **Proof Package Generated:** `2026-12-23 02:51:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `87cd2ab3d499b8d37ebabf7b4d6b720b01b37bb78bee1d9a2e546cc135351cd6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:51:11 UTC** (signed by DigiCert, serial `0xDF4C9A0EF299B435BC2E3568C6CD9B26`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:51 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf` | 851,739 | `f5fb100ef4278e1ffd763a405cf3e7a270de20721718d959b635963dd6d8f4e7` |
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v7.tex` | 163,269 | `6a9c94f96018d938f7a2f953fd1f74b6b010ba3326a63c14c05668b1be192fe7` |
| `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_source.zip` | 125,064 | `4213f5f7a54f004a4c63ed4dc0508bbd3668e851077b4ef7d7bb32edffad2409` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `87cd2ab3d499b8d37ebabf7b4d6b720b01b37bb78bee1d9a2e546cc135351cd6`) at **`2026-12-23 02:51:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf.tsr` certifies `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf` (SHA-256 `f5fb100ef4278e1ffd763a405cf3e7a270de20721718d959b635963dd6d8f4e7`) at **`2026-12-23 02:51:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `87cd2ab3d499b8d37ebabf7b4d6b720b01b37bb78bee1d9a2e546cc135351cd6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf.ots` certifies `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf` (SHA-256 `f5fb100ef4278e1ffd763a405cf3e7a270de20721718d959b635963dd6d8f4e7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:51 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549689
- **GitHub:** https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/expanded-v7
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549689`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/expanded-v7`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_turan-1967-hermite-strip`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf` and `Goel_Turan_1967_Hermite_strip_problem_expanded_v7_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
