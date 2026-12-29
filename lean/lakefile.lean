/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lake

/-!
# lean.lakefile

Machine-checked Lean 4 module.
-/

open Lake DSL

package «MirrorMetriplectic»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0-rc1"

@[default_target]
lean_lib «MirrorMetriplectic» where
  roots := #[`MirrorMetriplectic.Basic, `MirrorMetriplectic.PaperResults,
    `MirrorMetriplectic.Semantics]

@[default_target]
lean_lib «May16June1Tether» where
  roots := #[`May16June1Tether.Torus3, `May16June1Tether.May16Claims,
    `May16June1Tether.Semantics]
