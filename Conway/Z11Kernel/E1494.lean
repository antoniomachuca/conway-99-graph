import Conway.Z11Kernel
import Conway.Z11Kernel.L1495
import Conway.Z11Kernel.E1496

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1494 : rowOpen [] 6 9636 3 3 [] = true := by
  decide +kernel

theorem step_1494_0 : step 0 [] 6 9636 3 3 1 [] = some (7, 9636, 3, 3, 0, []) := by
  decide +kernel

theorem step_1494_1 : step 1 [] 6 9636 3 3 1 [] = some (7, 56292, 2, 2, 1, []) := by
  decide +kernel

theorem step_1494_2 : step 2 [] 6 9636 3 3 1 [] = none := by
  decide +kernel

theorem step_1494_3 : step 3 [] 6 9636 3 3 1 [] = none := by
  decide +kernel

theorem step_1494_4 : step 4 [] 6 9636 3 3 1 [] = none := by
  decide +kernel

theorem step_1494_5 : step 5 [] 6 9636 3 3 1 [] = none := by
  decide +kernel

theorem shape_1494 : search 194 [] 6 9636 3 3 1 9 [] =
    (((((search 193 [] 7 9636 3 3 0 9 [] ++ search 193 [] 7 56292 2 2 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1494]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1494_0, step_1494_1, step_1494_2, step_1494_3, step_1494_4, step_1494_5]

theorem empty_1494 : search 194 [] 6 9636 3 3 1 9 [] = [] := by
  rw [shape_1494]
  rw [leaf_1495, empty_1496]
  rfl
