# Cryptographic Timestamp Proof — paper_kontsevich-zagier-problem-1-decidable (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kontsevich-zagier-problem-1-decidable (v3)`
- **Proof Package Generated:** `2026-12-23 22:16:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `48c71216e6dd1837f249f5f41bb46a57e08247dff3e8546b639c498df5afd30c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:16:14 UTC** (signed by DigiCert, serial `0x3907FFAA4A52DE1603360B515DEB1750`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:16 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kontsevich_zagier_problem_1_decidable_v3.pdf` | 868,097 | `ff7bf31c49b0b0d6f4c701cc393cf879c2658d14615f3ab9bdab669dfece63d9` |
| `kontsevich_zagier_problem_1_decidable_v3.tex` | 189,250 | `e12c454d3821f70e992f2a9d74d6dcac247838e967fac472531dacc6a1469fbd` |
| `kontsevich_zagier_problem_1_decidable_v3_source.zip` | 56,825 | `d525aff5dd8c582a74ee869780629399cc979e5cafd4541d966a16fdf4408157` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `48c71216e6dd1837f249f5f41bb46a57e08247dff3e8546b639c498df5afd30c`) at **`2026-12-23 22:16:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kontsevich_zagier_problem_1_decidable_v3.pdf.tsr` certifies `kontsevich_zagier_problem_1_decidable_v3.pdf` (SHA-256 `ff7bf31c49b0b0d6f4c701cc393cf879c2658d14615f3ab9bdab669dfece63d9`) at **`2026-12-23 22:16:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `48c71216e6dd1837f249f5f41bb46a57e08247dff3e8546b639c498df5afd30c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kontsevich_zagier_problem_1_decidable_v3.pdf.ots` certifies `kontsevich_zagier_problem_1_decidable_v3.pdf` (SHA-256 `ff7bf31c49b0b0d6f4c701cc393cf879c2658d14615f3ab9bdab669dfece63d9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582445
- **GitHub:** https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582445`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kontsevich-zagier-problem-1-decidable (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kontsevich_zagier_problem_1_decidable_v3.pdf` and `kontsevich_zagier_problem_1_decidable_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
