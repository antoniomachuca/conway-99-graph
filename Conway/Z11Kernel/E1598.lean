import Conway.Z11Kernel
import Conway.Z11Kernel.L1599
import Conway.Z11Kernel.E1600

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1598 : rowOpen [] 5 3152 2 2 [] = true := by
  decide +kernel

theorem step_1598_0 : step 0 [] 5 3152 2 2 2 [] = some (6, 3152, 2, 2, 0, []) := by
  decide +kernel

theorem step_1598_1 : step 1 [] 5 3152 2 2 2 [] = some (6, 10928, 1, 1, 1, []) := by
  decide +kernel

theorem step_1598_2 : step 2 [] 5 3152 2 2 2 [] = none := by
  decide +kernel

theorem step_1598_3 : step 3 [] 5 3152 2 2 2 [] = none := by
  decide +kernel

theorem step_1598_4 : step 4 [] 5 3152 2 2 2 [] = none := by
  decide +kernel

theorem step_1598_5 : step 5 [] 5 3152 2 2 2 [] = none := by
  decide +kernel

theorem shape_1598 : search 195 [] 5 3152 2 2 2 9 [] =
    (((((search 194 [] 6 3152 2 2 0 9 [] ++ search 194 [] 6 10928 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1598]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1598_0, step_1598_1, step_1598_2, step_1598_3, step_1598_4, step_1598_5]

theorem empty_1598 : search 195 [] 5 3152 2 2 2 9 [] = [] := by
  rw [shape_1598]
  rw [leaf_1599, empty_1600]
  rfl
