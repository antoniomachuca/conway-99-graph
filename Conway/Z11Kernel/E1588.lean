import Conway.Z11Kernel
import Conway.Z11Kernel.L1589
import Conway.Z11Kernel.L1590
import Conway.Z11Kernel.L1591
import Conway.Z11Kernel.E1592

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1588 : rowOpen [] 2 20 9 19 [] = true := by
  decide +kernel

theorem step_1588_0 : step 0 [] 2 20 9 19 3 [] = some (3, 20, 9, 19, 0, []) := by
  decide +kernel

theorem step_1588_1 : step 1 [] 2 20 9 19 3 [] = some (3, 56, 8, 18, 1, []) := by
  decide +kernel

theorem step_1588_2 : step 2 [] 2 20 9 19 3 [] = some (3, 92, 7, 15, 2, []) := by
  decide +kernel

theorem step_1588_3 : step 3 [] 2 20 9 19 3 [] = some (3, 128, 6, 10, 3, []) := by
  decide +kernel

theorem step_1588_4 : step 4 [] 2 20 9 19 3 [] = none := by
  decide +kernel

theorem step_1588_5 : step 5 [] 2 20 9 19 3 [] = none := by
  decide +kernel

theorem shape_1588 : search 198 [] 2 20 9 19 3 9 [] =
    (((((search 197 [] 3 20 9 19 0 9 [] ++ search 197 [] 3 56 8 18 1 9 []) ++ search 197 [] 3 92 7 15 2 9 []) ++ search 197 [] 3 128 6 10 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1588]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1588_0, step_1588_1, step_1588_2, step_1588_3, step_1588_4, step_1588_5]

theorem empty_1588 : search 198 [] 2 20 9 19 3 9 [] = [] := by
  rw [shape_1588]
  rw [leaf_1589, leaf_1590, leaf_1591, empty_1592]
  rfl
