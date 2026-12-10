/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

import RegistrySolution

/-!
# Headline theorem checks and kernel dependency printout

Run `lake env lean PrintAxioms.lean` from `lean/` to inspect the exact types and kernel
dependencies of the two compared theorems in `RegistrySolution.lean`.
-/

#check @Shortcut.euclidean_shortcut_counterexample
#print axioms Shortcut.euclidean_shortcut_counterexample

#check @Shortcut.critical_dimension_shortcut_counterexample
#print axioms Shortcut.critical_dimension_shortcut_counterexample
