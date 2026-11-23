import Conway.Z11Kernel
import Conway.Z11Kernel.L2384
import Conway.Z11Kernel.E2385

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2383 : rowOpen [] 5 1600 4 4 [] = true := by
  decide +kernel

theorem step_2383_0 : step 0 [] 5 1600 4 4 1 [] = some (6, 1600, 4, 4, 0, []) := by
  decide +kernel

theorem step_2383_1 : step 1 [] 5 1600 4 4 1 [] = some (6, 9376, 3, 3, 1, []) := by
  decide +kernel

theorem step_2383_2 : step 2 [] 5 1600 4 4 1 [] = none := by
  decide +kernel

theorem step_2383_3 : step 3 [] 5 1600 4 4 1 [] = none := by
  decide +kernel

theorem step_2383_4 : step 4 [] 5 1600 4 4 1 [] = none := by
  decide +kernel

theorem step_2383_5 : step 5 [] 5 1600 4 4 1 [] = none := by
  decide +kernel

theorem shape_2383 : search 195 [] 5 1600 4 4 1 9 [] =
    (((((search 194 [] 6 1600 4 4 0 9 [] ++ search 194 [] 6 9376 3 3 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2383]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2383_0, step_2383_1, step_2383_2, step_2383_3, step_2383_4, step_2383_5]

theorem empty_2383 : search 195 [] 5 1600 4 4 1 9 [] = [] := by
  rw [shape_2383]
  rw [leaf_2384, empty_2385]
  rfl
