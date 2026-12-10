# Lean 4 Formalization (`Shortcut`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Petrunin's (2018) Shortcut Problem Has a Negative Answer in Three and Higher Dimensions"* (Dave Goel, v1.00, 26 pp.; Zenodo Concept DOI `10.5281/zenodo.24936205`, Hexagon `2612.00689`).

## Scope

- **Two standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`, 92-line pure Mathlib challenge, zero external hypotheses, zero custom postulates):
  1. `Shortcut.euclidean_shortcut_counterexample` — **Theorem 1 complete** (`K ⊂ [0, 1]^3`, `p 0 = 0`, `q 0 = 1`, `shortcutDist K p q ≥ 5 × 10^{-9}`, and `outsideLength (zeroPad k '' K) γ ≥ 5 × 10^{-9}` for every `k : ℕ` and every continuous curve `γ` in `ℝ^{3+k}`).
  2. `Shortcut.critical_dimension_shortcut_counterexample` — **Corollary 1.1 complete** (`shortcutDist K p q ≥ 2.5 × 10^{-9}`, `dimH K = lowerBoxDim K = upperBoxDim K = 2`, plus compact connected left-slab attachments `A ⊂ [0, 1]^{3+k}` realizing every real Hausdorff dimension `d ∈ [2, 3 + k]` while preserving `shortcutDist ≥ 2.5 × 10^{-9}`).
- **Companion proof library (`99` modules under `Shortcut/`, `100` library modules including root `Shortcut.lean`, `101` zero-sorry proof modules with `RegistrySolution.lean`, 100% unconditional on `[propext, Classical.choice, Quot.sound]`):**
  - Complete $C^{1,1}$ Bishop tube geometry, wide-disk injectivity, 5-region disjointness, and surviving-tree crossing contradictions (`Shortcut/Tube/*`, `Shortcut/Tree/*` — Lemmas 2.1–2.3, Proposition 3.1, Lemma 3.2).
  - **Theorem 2(a) complete** (`Shortcut/Dimension/TheoremTwoA.lean`, `hausdorff_two_null_threshold`, including Lemma 5.1 Banakh recursion in complete geodesic spaces).
  - **Theorem 3(a)** general geodesic ambient independence and Lipschitz pushforward (`Shortcut/Metric/Functorial.lean`).
- **Not formalized in Lean:** Corollary 1.2, Theorem 2(b)–(d), Theorem 3(a) Peano/arc identities, Theorem 3(b)–(d), Proposition 7.1, and Open Question 7.1.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for both targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
