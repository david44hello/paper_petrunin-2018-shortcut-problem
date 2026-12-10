# Kernel axiom audit

Lean reported dependencies for 9 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Shortcut.Tube.inner_counts` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.Tube.regularity_of_stages` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.Tube.stage_nesting` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.Tube.stage_wide_injective` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.critical_dimension_shortcut_counterexample` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.euclidean_shortcut_counterexample` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.hausdorff_two_null_threshold` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.shortcutDist_isometryEquiv` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Shortcut.shortcutDist_map_of_geodesics` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
