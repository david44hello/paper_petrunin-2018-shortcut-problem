# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.00`
manuscript (*Petrunin's (2018) Shortcut Problem Has a Negative Answer in Three and Higher
Dimensions*, Dave Goel, December 7, 2026, 26 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **100% unconditional** and depend strictly on Mathlib
and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Shortcut.euclidean_shortcut_counterexample`** (**Theorem 1 complete**, `thm:main-disproof`,
   lines `132–137`, proved via `Shortcut/Paper.lean` and `Shortcut/{Tube,Tree,Metric}/*`):
   - Constructs the explicit nested-tube continuum `K = Tube.limitSet .fixed ⊂ [0, 1]^3` with
     opposite-face endpoints `p, q ∈ K` (`p 0 = 0`, `q 0 = 1`).
   - Proves `IsCompact K`, `IsConnected K`, `K ⊆ cube`, `ENNReal.ofReal (5 / 1000000000) ≤
     shortcutDist K p q`, and for every `k : ℕ` (ambient dimension `n = 3 + k`) and every
     continuous curve `γ : Curve (zeroPad k p) (zeroPad k q)` (allowing infinite total variation),
     `ENNReal.ofReal (5 / 1000000000) ≤ outsideLength (zeroPad k '' K) γ.val`.

2. **`Shortcut.critical_dimension_shortcut_counterexample`** (**Corollary 1.1 complete**,
   `cor:critical-dim`, lines `139–145`, proved via `Shortcut/Paper.lean` and
   `Shortcut/{Tube,Tree,Dimension,Metric}/*`):
   - Constructs the varying-schedule continuum `K = Tube.limitSet .varying ⊂ [0, 1]^3` with
     opposite-face endpoints `p, q ∈ K` (`p 0 = 0`, `q 0 = 1`).
   - Proves `ENNReal.ofReal (5 / 2000000000) ≤ shortcutDist K p q` and exact critical dimension
     `dimH K = 2 ∧ lowerBoxDim K = 2 ∧ upperBoxDim K = 2` (upper box-dimension from all-radii
     covering estimates in `Dimension/ExplicitBox.lean`, matching lower bound `dimH K ≥ 2` from
     the unconditional Theorem 2(a) `ℋ^2`-null threshold in `Dimension/TheoremTwoA.lean`).
   - For every `k : ℕ` and every real `d ∈ [2, 3 + k]`, produces a compact connected attachment
     `A ⊂ [0, 1]^{3+k}` confined to the left slab `x_0 ≤ 1/20` containing `zeroPad k p` with
     `dimH A = dimH (zeroPad k '' K ∪ A) = ENNReal.ofReal d` and
     `ENNReal.ofReal (5 / 2000000000) ≤ shortcutDist (zeroPad k '' K ∪ A) (zeroPad k p) (zeroPad k q)`.

## 2. Companion Library Modules (`Shortcut/`)

All `99` modules under `Shortcut/` (`100` library modules including root `Shortcut.lean`; `101`
zero-sorry proof modules with `RegistrySolution.lean`) are **100% unconditional** and compile with
zero `sorry` on `[propext, Classical.choice, Quot.sound]`:

- **`Shortcut/Tube/*` (Lemmas 2.1, 2.2, 2.3):** Explicit $C^{1,1}$ Bishop tube frames,
  continuous first derivative with Lipschitz unit tangent, homeomorphic arclength cylinder
  parametrization (`Tube.regularity_of_stages`), global wide-disk injectivity
  (`Tube.stage_wide_injective`), nested stage inclusion (`Tube.stage_nesting`), and short-chord
  ordered-crossing itinerary bounds (`Tube.inner_counts`).
- **`Shortcut/Tree/*` (Proposition 3.1, Lemma 3.2):** Surviving-tree family, inner `3^k`-crossing
  lemma, fixed-schedule and varying-schedule curve-length contradictions (`Tree/Limit.lean`,
  `Tree/Variable.lean`, `Tree/Attachment.lean`).
- **`Shortcut/Dimension/TheoremTwoA.lean` (Theorem 2(a) complete & Lemma 5.1):**
  `Shortcut.hausdorff_two_null_threshold` — proves that every compact connected metric space with
  `ℋ^2(K) = 0` has vanishing positive-mesh subcontinuum-chain cost, vanishing intrinsic shortcut
  distance, and vanishing outside-length shortcut distance in any complete geodesic ambient space
  (via Banakh recursion in complete geodesic spaces).
- **`Shortcut/Metric/Functorial.lean` (Theorem 3(a), geodesic ambient independence & Lipschitz
  pushforward):** `Shortcut.shortcutDist_map_of_geodesics` and `Shortcut.shortcutDist_isometryEquiv`.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Corollary 1.2** (Bing planar embedding, Banakh planar shortcut theorem, bi-Lipschitz
  non-embeddability into `ℝ^2`);
- **Theorem 2(b)–(d)** (countably 2-rectifiable continua, light maps with dense `ℋ^1`-null
  fibers, `ℓ^1`-weighted inverse limits in `ℓ^2`);
- **Theorem 3(a)** Peano-continuum / embedded-arc identities and **Theorem 3(b)–(d)** (dual
  `1`-Lipschitz characterization, monotone quotient structure, fat-Cantor separation of `b_K`
  from `d_K`);
- **Proposition 7.1** (infinite `ℋ^2`-measure of surviving-tree counterexamples) and **Open
  Question 7.1**.

## 4. Verification

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `18a56b90ade0f81d6b810db743cc91edfadc84f4` (tree `f8aedd7a1caa92a61ee5d8b699a57bf513cee9f1`;
all 103 `.lean` files, comparator inputs, claim maps, scripts, and build manifests carry over
byte-identically to the final commit):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 3/3 OK; source hygiene scan
   clean; `2,830` build jobs, `0` errors and `0` warnings across all `99` modules under
   `Shortcut/`, root `Shortcut.lean`, and `RegistrySolution.lean` = `101` zero-sorry proof modules
   total; `9` distinct mapped declarations across `6` mapped rows, `5` unmapped; `AUDIT.md`
   matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: both Comparator targets
   and all `417/417` public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `99` modules under `Shortcut/` + `1` declaration-free root parent
     (`Shortcut.lean`) = `100` inventoried (`1,190 s`, peak RSS `2.6 GB`).
   - `leanexport`: `2,298/2,298` safe names covered (`missing=0`), `44,626` declaration records
     (`316,475,067` bytes, SHA-256 `e4c513d73a6edb4944a2f1ef87d9f9dd147016b0e7e79ab7d600a414e0f7afb9`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `44,623` decls, bundled `nanoda`
     `46,641` decls, `con-leche --verified` `44,626` decls, `con-ron --verified` `44,626` decls)
     plus standalone `nanoda 0.4.32` (`46,641` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs)**: standard mode
   (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels: `Lean
   paranoid`, `lean4lean` `43,142` decls, `nanoda`, `con-leche --verified` `43,145` decls,
   `con-ron --verified` `43,145` decls, `Lean default`), plus a mutated-definition negative control
   (mutating `time` interval `Icc 0 1` to `Icc 0 2`) rejected cleanly (`exit 1`).
