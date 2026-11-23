import Conway.Z11Kernel
import Conway.Z11Kernel.L19
import Conway.Z11Kernel.L20
import Conway.Z11Kernel.E21

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_18 : rowOpen [] 6 18702 2 4 [] = true := by
  decide +kernel

theorem step_18_0 : step 0 [] 6 18702 2 4 2 [] = some (7, 18702, 2, 4, 0, []) := by
  decide +kernel

theorem step_18_1 : step 1 [] 6 18702 2 4 2 [] = some (7, 65358, 1, 3, 1, []) := by
  decide +kernel

theorem step_18_2 : step 2 [] 6 18702 2 4 2 [] = some (7, 112014, 0, 0, 2, []) := by
  decide +kernel

theorem step_18_3 : step 3 [] 6 18702 2 4 2 [] = none := by
  decide +kernel

theorem step_18_4 : step 4 [] 6 18702 2 4 2 [] = none := by
  decide +kernel

theorem step_18_5 : step 5 [] 6 18702 2 4 2 [] = none := by
  decide +kernel

theorem shape_18 : search 194 [] 6 18702 2 4 2 9 [] =
    (((((search 193 [] 7 18702 2 4 0 9 [] ++ search 193 [] 7 65358 1 3 1 9 []) ++ search 193 [] 7 112014 0 0 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_18]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_18_0, step_18_1, step_18_2, step_18_3, step_18_4, step_18_5]

theorem empty_18 : search 194 [] 6 18702 2 4 2 9 [] = [] := by
  rw [shape_18]
  rw [leaf_19, leaf_20, empty_21]
  rfl
