# Petrunin's (2018) Shortcut Problem Has a Negative Answer in Three and Higher Dimensions, and the Critical Hausdorff Dimension Is 2

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/TXARA.SCTXG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567861  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24936205  
**Hexagon Math:** https://hexagonmath.org/2612.00689

## Abstract

We resolve Anton Petrunin's connected-set shortcut problem in the negative. For every Euclidean dimension n >= 3, we give an explicit, elementary construction of a compact connected subset K subset [0, 1]^3 subset R^n with two points p, q in K such that every continuous curve joining p to q in R^n spends at least a fixed positive length outside K. By varying the stage-by-stage contraction ratios, K achieves exact Hausdorff and box-counting dimension dim_H(K) = dim_B(K) = 2, sharply matching a universal metric-space threshold proved here: every continuum with H^2(K) = 0 admits arbitrarily short shortcuts. Because K is topologically a 1-dimensional chainable continuum, it embeds topologically into the plane (where Taras Banakh's planar theorem guarantees shortcuts), showing that even among Euclidean continua the shortcut property is strictly a metric and bi-Lipschitz invariant rather than a topological invariant, and ruling out any bi-Lipschitz embedding of K into R^2. We also establish positive shortcut criteria for countably 2-rectifiable continua in R^n, for continua admitting light maps f : K -> R whose H^1-null fibers occur over a dense set of values, and for l^1-weighted inverse limits of intervals in l^2. Finally, we prove ambient independence, a dual 1-Lipschitz characterization, and monotone quotient structure for the shortcut pseudometric, and give an elementary planar continuum separating Banakh's single-step subcontinuum-chain condition from Petrunin's shortcut property in all n >= 2.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_petrunin-2018-shortcut-problem/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000028&version=1 ). All 2 checked statements (Theorem 1, and Corollary 1.1 except for its last sentence, the critical dimension for all continua) are proved unconditionally using only Lean's three standard axioms. Theorems 2 and 3, Corollary 1.2, and Proposition 7.1 are not formalized as stated.

## Contents

- `paper/Goel_Petrunin_shortcut_problem_critical_dimension_v2.pdf`: the paper (v2, 27 pages).
- `paper/Goel_Petrunin_shortcut_problem_critical_dimension_v2.tex`: its LaTeX source.
- `paper/figures/fig1_before_after_phase.pdf, paper/figures/fig2_normal_packing.pdf, paper/figures/fig3_slab_routing_and_tree.pdf, paper/figures/fig4_fat_cantor_separation.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:14:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
