import Conway.Z11Kernel
import Conway.Z11Kernel.L633
import Conway.Z11Kernel.E634

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_632 : rowOpen [] 6 11142 2 2 [] = true := by
  decide +kernel

theorem step_632_0 : step 0 [] 6 11142 2 2 1 [] = some (7, 11142, 2, 2, 0, []) := by
  decide +kernel

theorem step_632_1 : step 1 [] 6 11142 2 2 1 [] = some (7, 57798, 1, 1, 1, []) := by
  decide +kernel

theorem step_632_2 : step 2 [] 6 11142 2 2 1 [] = none := by
  decide +kernel

theorem step_632_3 : step 3 [] 6 11142 2 2 1 [] = none := by
  decide +kernel

theorem step_632_4 : step 4 [] 6 11142 2 2 1 [] = none := by
  decide +kernel

theorem step_632_5 : step 5 [] 6 11142 2 2 1 [] = none := by
  decide +kernel

theorem shape_632 : search 194 [] 6 11142 2 2 1 9 [] =
    (((((search 193 [] 7 11142 2 2 0 9 [] ++ search 193 [] 7 57798 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_632]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_632_0, step_632_1, step_632_2, step_632_3, step_632_4, step_632_5]

theorem empty_632 : search 194 [] 6 11142 2 2 1 9 [] = [] := by
  rw [shape_632]
  rw [leaf_633, empty_634]
  rfl
