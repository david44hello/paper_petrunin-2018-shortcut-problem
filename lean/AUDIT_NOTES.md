# Audit Notes (Paper v1.00)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.00`
LaTeX source of *Petrunin's (2018) Shortcut Problem Has a Negative Answer in Three and Higher
Dimensions* (Dave Goel, December 7, 2026; Zenodo `10.5281/zenodo.24936206`, Concept DOI
`10.5281/zenodo.24936205`, Hexagon `2612.00689`):

| File | MD5 |
| --- | --- |
| `P080_focused_v1.00_a3368cfa.tex` | `a3368cfa3fb16b8681b22301a86b0874` |
| `P080_focused_v1.00_c1ed2f6a.pdf` | `c1ed2f6a60eaf809c56f6d613d7b8f22` |

## External Inputs & Scope Caveats

1. **100% Unconditional Formalization (ZERO external hypotheses, ZERO custom postulates):**
   Both standalone Palomar Comparator targets (`Shortcut.euclidean_shortcut_counterexample` for
   **Theorem 1** complete and `Shortcut.critical_dimension_shortcut_counterexample` for
   **Corollary 1.1** complete) and all `99` companion library modules under `Shortcut/` (`100`
   library modules including root `Shortcut.lean`, `101` zero-sorry proof modules with
   `RegistrySolution.lean`) are **100% unconditional**, depending strictly on Mathlib and Lean's
   three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Concrete Representation in `RegistryChallenge.lean` (92 lines):**
   - Ambient Euclidean space is `EuclideanSpace ℝ (Fin n)` (`n = 3` and `n = 3 + k` via
     `zeroPad k`), with `cube := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}`.
   - A continuous curve joining `p` to `q` is a function `γ : ℝ → X` continuous on `[0, 1]`
     with `γ 0 = p`, `γ 1 = q`; `outsideLength K γ` sums the extended-real variations
     `eVariationOn γ (Icc g.1 g.2)` over all maximal excursion intervals `g : Gap (traceTimes K γ)`
     (allowing infinite total variation); `shortcutDist K p q` takes the infimum over all such
     continuous curves.
   - `dimH` is Mathlib's Hausdorff dimension; `lowerBoxDim` and `upperBoxDim` are formulated via
     critical cover exponents for finite external closed-ball covers `PowerCover K r d`.
   - Theorem 1 proves lower bound `5 × 10^{-9}`; Corollary 1.1 proves lower bound `2.5 × 10^{-9}`
     (`5 / 2000000000`) and left-slab attachment `x_0 ≤ 1/20` realizing every real `d ∈ [2, 3 + k]`.
3. **Partial paper scope:**
   **Corollary 1.2** (Bing planar embedding, Banakh planar theorem, bi-Lipschitz non-embeddability),
   **Theorem 2(b)–(d)** (2-rectifiable continua, light maps, `ℓ^1`-weighted inverse limits),
   **Theorem 3(a)** Peano-continuum / embedded-arc identities, **Theorem 3(b)–(d)** (dual
   `1`-Lipschitz characterization, monotone quotient, fat-Cantor `b_K`/`d_K` separation),
   **Proposition 7.1**, and **Open Question 7.1** are NOT formalized in Lean and are recorded
   honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `Shortcut/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the 2 deliberate statement-side `sorry`
     placeholders (`92` lines, lines `74` and `90`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
