# Cryptographic Timestamp Proof — paper_turan-1967-hermite-strip (v7)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_turan-1967-hermite-strip (v7)`
- **Proof Package Generated:** `2026-12-23 02:26:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f018d01878f2ea745ab573db2a18641e4939c9155e209be92a8bc68b58540137`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:26:10 UTC** (signed by DigiCert, serial `0x1DC4CA349925475122B2C6BEC9E5A862`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf` | 734,514 | `23bab7cd2040f56e1f6107aa451b5fb20b94540650151f51d8e44a51dc0a6f09` |
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v7.tex` | 126,752 | `d8e95dc412a70b15931f7de17239efbebf4c297ca0f660b3ed58de52d4cf5963` |
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_source.zip` | 100,876 | `9cc8f855be42c2e7485d01bf5a62b3b60a4f9cd6c8247689c8bda07ad96d6320` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f018d01878f2ea745ab573db2a18641e4939c9155e209be92a8bc68b58540137`) at **`2026-12-23 02:26:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf.tsr` certifies `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf` (SHA-256 `23bab7cd2040f56e1f6107aa451b5fb20b94540650151f51d8e44a51dc0a6f09`) at **`2026-12-23 02:26:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f018d01878f2ea745ab573db2a18641e4939c9155e209be92a8bc68b58540137`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf.ots` certifies `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf` (SHA-256 `23bab7cd2040f56e1f6107aa451b5fb20b94540650151f51d8e44a51dc0a6f09`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549379
- **GitHub:** https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v7
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549379`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v7`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_turan-1967-hermite-strip`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_turan-1967-hermite-strip (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf` and `Goel_Turan_1967_Hermite_strip_problem_resolved_v7_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
