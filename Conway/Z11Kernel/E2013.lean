import Conway.Z11Kernel
import Conway.Z11Kernel.L2014
import Conway.Z11Kernel.E2015

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2013 : rowOpen [] 6 9602 2 2 [] = true := by
  decide +kernel

theorem step_2013_0 : step 0 [] 6 9602 2 2 1 [] = some (7, 9602, 2, 2, 0, []) := by
  decide +kernel

theorem step_2013_1 : step 1 [] 6 9602 2 2 1 [] = some (7, 56258, 1, 1, 1, []) := by
  decide +kernel

theorem step_2013_2 : step 2 [] 6 9602 2 2 1 [] = none := by
  decide +kernel

theorem step_2013_3 : step 3 [] 6 9602 2 2 1 [] = none := by
  decide +kernel

theorem step_2013_4 : step 4 [] 6 9602 2 2 1 [] = none := by
  decide +kernel

theorem step_2013_5 : step 5 [] 6 9602 2 2 1 [] = none := by
  decide +kernel

theorem shape_2013 : search 194 [] 6 9602 2 2 1 9 [] =
    (((((search 193 [] 7 9602 2 2 0 9 [] ++ search 193 [] 7 56258 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2013]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2013_0, step_2013_1, step_2013_2, step_2013_3, step_2013_4, step_2013_5]

theorem empty_2013 : search 194 [] 6 9602 2 2 1 9 [] = [] := by
  rw [shape_2013]
  rw [leaf_2014, empty_2015]
  rfl
