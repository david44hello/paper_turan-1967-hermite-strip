# Cryptographic Timestamp Proof — paper_turan-1967-hermite-strip (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_turan-1967-hermite-strip (v6)`
- **Proof Package Generated:** `2026-12-22 16:09:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9f4782a7f1ddc2e24255ec4d6ebcc78b3f282d0120040332c02761332efe6999`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 16:09:41 UTC** (signed by DigiCert, serial `0x14DBEA6F5FFEBC5725C95CC788CEB47B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf` | 734,341 | `a9bb2702e9513f6fa3ca29d4931d931f7efa9677c9676c08f32d1b77bca35270` |
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.tex` | 126,545 | `6fac7bea909a39d3109e367a9e4621560a7533c12b7194570bb7f0cbc6e318e4` |
| `Goel_Turan_1967_Hermite_strip_problem_resolved_v6_source.zip` | 100,845 | `71be35a5480de83954181db0c3af7bcc73e09246b8e77518aa80cf9f6e261a03` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9f4782a7f1ddc2e24255ec4d6ebcc78b3f282d0120040332c02761332efe6999`) at **`2026-12-22 16:09:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf.tsr` certifies `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf` (SHA-256 `a9bb2702e9513f6fa3ca29d4931d931f7efa9677c9676c08f32d1b77bca35270`) at **`2026-12-22 16:09:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9f4782a7f1ddc2e24255ec4d6ebcc78b3f282d0120040332c02761332efe6999`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf.ots` certifies `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf` (SHA-256 `a9bb2702e9513f6fa3ca29d4931d931f7efa9677c9676c08f32d1b77bca35270`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25534038
- **GitHub:** https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25534038`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_turan-1967-hermite-strip/tree/v6`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_turan-1967-hermite-strip`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf` and `Goel_Turan_1967_Hermite_strip_problem_resolved_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
