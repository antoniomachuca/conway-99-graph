import Conway.Z11Kernel
import Conway.Z11Kernel.L1488
import Conway.Z11Kernel.L1489
import Conway.Z11Kernel.E1490
import Conway.Z11Kernel.L1581

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1487 : rowOpen [] 3 132 7 9 [] = true := by
  decide +kernel

theorem step_1487_0 : step 0 [] 3 132 7 9 3 [] = some (4, 132, 7, 9, 0, []) := by
  decide +kernel

theorem step_1487_1 : step 1 [] 3 132 7 9 3 [] = some (4, 348, 6, 8, 1, []) := by
  decide +kernel

theorem step_1487_2 : step 2 [] 3 132 7 9 3 [] = some (4, 564, 5, 5, 2, []) := by
  decide +kernel

theorem step_1487_3 : step 3 [] 3 132 7 9 3 [] = some (4, 780, 4, 0, 3, []) := by
  decide +kernel

theorem step_1487_4 : step 4 [] 3 132 7 9 3 [] = none := by
  decide +kernel

theorem step_1487_5 : step 5 [] 3 132 7 9 3 [] = none := by
  decide +kernel

theorem shape_1487 : search 197 [] 3 132 7 9 3 9 [] =
    (((((search 196 [] 4 132 7 9 0 9 [] ++ search 196 [] 4 348 6 8 1 9 []) ++ search 196 [] 4 564 5 5 2 9 []) ++ search 196 [] 4 780 4 0 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1487]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1487_0, step_1487_1, step_1487_2, step_1487_3, step_1487_4, step_1487_5]

theorem empty_1487 : search 197 [] 3 132 7 9 3 9 [] = [] := by
  rw [shape_1487]
  rw [leaf_1488, leaf_1489, empty_1490, leaf_1581]
  rfl
