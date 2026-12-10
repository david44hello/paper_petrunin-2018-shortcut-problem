# Disproof of Petrunin's (2018) Shortcut Problem and Exact Critical Dimension Two (Theorem 1 & Corollary 1.1) — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.00 (December 7, 2026)  
**Paper:** *Petrunin's (2018) Shortcut Problem Has a Negative Answer in Three and Higher Dimensions* (26 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24936205 (v1.00: https://doi.org/10.5281/zenodo.24936206)  
**Hexagon:** https://hexagonmath.org/2612.00689

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of **Theorem 1** (complete disproof of Petrunin's shortcut problem for all `n ≥ 3`), **Corollary 1.1** (exact critical Hausdorff and box-counting dimension `2` plus arbitrary prescribed Hausdorff dimensions `d ∈ [2, n]` via left-slab attachments), **Theorem 2(a)** (universal `ℋ^2(K) = 0` metric-space threshold), and **Theorem 3(a)** (general geodesic ambient independence and Lipschitz pushforward), built across `99` modules under `lean/Shortcut/` (`100` library modules including root `lean/Shortcut.lean`, `101` zero-sorry proof modules with `lean/RegistrySolution.lean`):

- **Two standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 92 lines, pure Mathlib, zero external hypotheses, 2 deliberate statement-side `sorry` placeholders):**
  1. **`Shortcut.euclidean_shortcut_counterexample`** (**Theorem 1 complete**): constructs an explicit compact connected set `K ⊂ [0, 1]^3` with opposite-face points `p, q ∈ K` (`p 0 = 0`, `q 0 = 1`) such that `shortcutDist K p q ≥ 5 × 10^{-9}` and, for every `k : ℕ` (ambient dimension `3 + k`) and every continuous curve `γ : [0, 1] → ℝ^{3+k}` from `zeroPad k p` to `zeroPad k q` (allowing infinite total variation), `outsideLength (zeroPad k '' K) γ ≥ 5 × 10^{-9}`.
  2. **`Shortcut.critical_dimension_shortcut_counterexample`** (**Corollary 1.1 complete**): constructs a second compact connected set `K ⊂ [0, 1]^3` with opposite-face points `p, q ∈ K` such that `shortcutDist K p q ≥ 2.5 × 10^{-9}` and `dimH K = lowerBoxDim K = upperBoxDim K = 2`; and for every `k : ℕ` and every real `d ∈ [2, 3 + k]`, produces a compact connected attachment `A ⊂ [0, 1]^{3+k}` in the left slab `x_0 ≤ 1/20` containing `zeroPad k p` such that `dimH A = dimH (zeroPad k '' K ∪ A) = d` and `shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q) ≥ 2.5 × 10^{-9}`.

- **Unconditional companion library (`lean/Shortcut/`, 99 modules + root `Shortcut.lean`):**
  - `Shortcut/Tube/*` (`Tube.regularity_of_stages`, `Tube.stage_wide_injective`, `Tube.stage_nesting`, `Tube.inner_counts`): complete $C^{1,1}$ Bishop tube geometry, global wide-disk injectivity, 5-region U-turn disjointness, homeomorphic arclength cylinder parametrization, and short-chord itinerary bounds (**Lemmas 2.1, 2.2, 2.3**).
  - `Shortcut/Tree/*` (`Limit.lean`, `Variable.lean`, `Survival.lean`, `Crossings.lean`, `Attachment.lean`): surviving-tree family, inner `3^k`-crossing lemma, fixed-schedule and varying-schedule curve-length contradictions (**Proposition 3.1, Lemma 3.2**).
  - `Shortcut/Dimension/TheoremTwoA.lean`: **Theorem 2(a) complete** (`Shortcut.hausdorff_two_null_threshold`) — every continuum with `ℋ^2(K) = 0` has vanishing positive-mesh subcontinuum-chain cost, vanishing intrinsic shortcut distance, and vanishing geodesic ambient outside-length shortcut distance (including **Lemma 5.1** Banakh recursion in complete geodesic spaces).
  - `Shortcut/Metric/Functorial.lean`: **Theorem 3(a)** (`Shortcut.shortcutDist_map_of_geodesics`, `Shortcut.shortcutDist_isometryEquiv`) — general geodesic ambient independence and Lipschitz pushforward.

All `99` modules under `lean/Shortcut/`, root `lean/Shortcut.lean`, and `lean/RegistrySolution.lean` (`101` zero-sorry proof modules total) build with **zero `sorry`, zero custom Lean axioms, zero external hypotheses, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing two deliberate `sorry` placeholders.

**Not formalized in Lean:** **Corollary 1.2** (Bing planar embedding, Banakh planar shortcut theorem, and bi-Lipschitz non-embeddability), **Theorem 2(b)–(d)** (countably 2-rectifiable continua, light maps with dense `ℋ^1`-null fibers, `ℓ^1`-weighted inverse limits in `ℓ^2`), **Theorem 3(a)** Peano-continuum / embedded-arc identities and **Theorem 3(b)–(d)** (dual `1`-Lipschitz characterization, monotone quotient structure, fat-Cantor separation of `b_K` from `d_K`), **Proposition 7.1** (infinite `ℋ^2`-measure of surviving-tree counterexamples), and **Open Question 7.1** are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Shortcut/`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
