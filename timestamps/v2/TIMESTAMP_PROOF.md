# Cryptographic Timestamp Proof — paper_petrunin-2018-shortcut-problem (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_petrunin-2018-shortcut-problem (v2)`
- **Proof Package Generated:** `2026-12-23 14:14:04 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `deaa7e0f30af8f98e9b41baf42a6110f6d84f03dc7882d955d57f1d735edcaab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:14:02 UTC** (signed by DigiCert, serial `0xA49CD20A4B56824FB18A87B848E0E8D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:14 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf` | 871,938 | `095f422fb93283088c4ac592217f155f79df394e81b3eb2a566891719733ae5f` |
| `Goel_Petrunin_shortcut_problem_critical_dimension_v2.tex` | 108,670 | `0861da10aaf46fcd95b1dbf88a339ae35f0c8816e60bbfcf4f85e2fbc1a0a62d` |
| `Goel_Petrunin_shortcut_problem_critical_dimension_v2_source.zip` | 289,584 | `f85ec36647f9b32429a38b50df63a32bfb5baa643358d115d96d74f68ac7d8ce` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `deaa7e0f30af8f98e9b41baf42a6110f6d84f03dc7882d955d57f1d735edcaab`) at **`2026-12-23 14:14:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf.tsr` certifies `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf` (SHA-256 `095f422fb93283088c4ac592217f155f79df394e81b3eb2a566891719733ae5f`) at **`2026-12-23 14:14:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `deaa7e0f30af8f98e9b41baf42a6110f6d84f03dc7882d955d57f1d735edcaab`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf.ots` certifies `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf` (SHA-256 `095f422fb93283088c4ac592217f155f79df394e81b3eb2a566891719733ae5f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567861
- **GitHub:** https://github.com/david44hello/paper_petrunin-2018-shortcut-problem/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567861`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_petrunin-2018-shortcut-problem/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_petrunin-2018-shortcut-problem`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf` and `Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
