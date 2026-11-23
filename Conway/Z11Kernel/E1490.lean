import Conway.Z11Kernel
import Conway.Z11Kernel.L1491
import Conway.Z11Kernel.E1492
import Conway.Z11Kernel.L1580

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1490 : rowOpen [] 4 564 5 5 [] = true := by
  decide +kernel

theorem step_1490_0 : step 0 [] 4 564 5 5 2 [] = some (5, 564, 5, 5, 0, []) := by
  decide +kernel

theorem step_1490_1 : step 1 [] 4 564 5 5 2 [] = some (5, 1860, 4, 4, 1, []) := by
  decide +kernel

theorem step_1490_2 : step 2 [] 4 564 5 5 2 [] = some (5, 3156, 3, 1, 2, []) := by
  decide +kernel

theorem step_1490_3 : step 3 [] 4 564 5 5 2 [] = none := by
  decide +kernel

theorem step_1490_4 : step 4 [] 4 564 5 5 2 [] = none := by
  decide +kernel

theorem step_1490_5 : step 5 [] 4 564 5 5 2 [] = none := by
  decide +kernel

theorem shape_1490 : search 196 [] 4 564 5 5 2 9 [] =
    (((((search 195 [] 5 564 5 5 0 9 [] ++ search 195 [] 5 1860 4 4 1 9 []) ++ search 195 [] 5 3156 3 1 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1490]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1490_0, step_1490_1, step_1490_2, step_1490_3, step_1490_4, step_1490_5]

theorem empty_1490 : search 196 [] 4 564 5 5 2 9 [] = [] := by
  rw [shape_1490]
  rw [leaf_1491, empty_1492, leaf_1580]
  rfl
