import Conway.Z11Kernel
import Conway.Z11Kernel.L635
import Conway.Z11Kernel.E636

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_634 : rowOpen [] 7 57798 1 1 [] = true := by
  decide +kernel

theorem step_634_0 : step 0 [] 7 57798 1 1 1 [] = some (8, 57798, 1, 1, 0, []) := by
  decide +kernel

theorem step_634_1 : step 1 [] 7 57798 1 1 1 [] = some (8, 337734, 0, 0, 1, []) := by
  decide +kernel

theorem step_634_2 : step 2 [] 7 57798 1 1 1 [] = none := by
  decide +kernel

theorem step_634_3 : step 3 [] 7 57798 1 1 1 [] = none := by
  decide +kernel

theorem step_634_4 : step 4 [] 7 57798 1 1 1 [] = none := by
  decide +kernel

theorem step_634_5 : step 5 [] 7 57798 1 1 1 [] = none := by
  decide +kernel

theorem shape_634 : search 193 [] 7 57798 1 1 1 9 [] =
    (((((search 192 [] 8 57798 1 1 0 9 [] ++ search 192 [] 8 337734 0 0 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_634]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_634_0, step_634_1, step_634_2, step_634_3, step_634_4, step_634_5]

theorem empty_634 : search 193 [] 7 57798 1 1 1 9 [] = [] := by
  rw [shape_634]
  rw [leaf_635, empty_636]
  rfl
