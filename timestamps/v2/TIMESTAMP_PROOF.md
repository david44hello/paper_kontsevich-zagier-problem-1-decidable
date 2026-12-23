# Cryptographic Timestamp Proof — paper_kontsevich-zagier-problem-1-decidable (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kontsevich-zagier-problem-1-decidable (v2)`
- **Proof Package Generated:** `2026-12-23 05:27:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b228b008dee1028f28aa2d1b89d908b4fa27bde3d323632e97f4763d5fc1f7a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:27:11 UTC** (signed by DigiCert, serial `0x7369FE71395A84621635BBC2E36D963C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf` | 857,059 | `64834f0ffd7a035daa7aab6694b48f6209d9376fa9ca641fb5edb4f8b8dc752e` |
| `kontsevich_zagier_problem_1_decidable_v2.tex` | 181,751 | `6b371718c6490abbd888387eee18d760b40073eb9ad608b70359638c79d25714` |
| `kontsevich_zagier_problem_1_decidable_v2_source.zip` | 54,649 | `ccb204ef0f59d2f4961cdd980089f3f1065b5e302ff140738532fa344e340737` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b228b008dee1028f28aa2d1b89d908b4fa27bde3d323632e97f4763d5fc1f7a4`) at **`2026-12-23 05:27:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf.tsr` certifies `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf` (SHA-256 `64834f0ffd7a035daa7aab6694b48f6209d9376fa9ca641fb5edb4f8b8dc752e`) at **`2026-12-23 05:27:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b228b008dee1028f28aa2d1b89d908b4fa27bde3d323632e97f4763d5fc1f7a4`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf.ots` certifies `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf` (SHA-256 `64834f0ffd7a035daa7aab6694b48f6209d9376fa9ca641fb5edb4f8b8dc752e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25552936
- **GitHub:** https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25552936`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf` and `kontsevich_zagier_problem_1_decidable_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
