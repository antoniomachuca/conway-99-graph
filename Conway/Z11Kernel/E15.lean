import Conway.Z11Kernel
import Conway.Z11Kernel.L16
import Conway.Z11Kernel.L17
import Conway.Z11Kernel.E18

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_15 : rowOpen [] 5 3150 4 8 [] = true := by
  decide +kernel

theorem step_15_0 : step 0 [] 5 3150 4 8 2 [] = some (6, 3150, 4, 8, 0, []) := by
  decide +kernel

theorem step_15_1 : step 1 [] 5 3150 4 8 2 [] = some (6, 10926, 3, 7, 1, []) := by
  decide +kernel

theorem step_15_2 : step 2 [] 5 3150 4 8 2 [] = some (6, 18702, 2, 4, 2, []) := by
  decide +kernel

theorem step_15_3 : step 3 [] 5 3150 4 8 2 [] = none := by
  decide +kernel

theorem step_15_4 : step 4 [] 5 3150 4 8 2 [] = none := by
  decide +kernel

theorem step_15_5 : step 5 [] 5 3150 4 8 2 [] = none := by
  decide +kernel

theorem shape_15 : search 195 [] 5 3150 4 8 2 9 [] =
    (((((search 194 [] 6 3150 4 8 0 9 [] ++ search 194 [] 6 10926 3 7 1 9 []) ++ search 194 [] 6 18702 2 4 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_15]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_15_0, step_15_1, step_15_2, step_15_3, step_15_4, step_15_5]

theorem empty_15 : search 195 [] 5 3150 4 8 2 9 [] = [] := by
  rw [shape_15]
  rw [leaf_16, leaf_17, empty_18]
  rfl
