import Conway.Z11Kernel
import Conway.Z11Kernel.E1603

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1602 : rowOpen [] 7 57584 0 0 [] = true := by
  decide +kernel

theorem step_1602_0 : step 0 [] 7 57584 0 0 1 [] = some (8, 57584, 0, 0, 0, []) := by
  decide +kernel

theorem step_1602_1 : step 1 [] 7 57584 0 0 1 [] = none := by
  decide +kernel

theorem step_1602_2 : step 2 [] 7 57584 0 0 1 [] = none := by
  decide +kernel

theorem step_1602_3 : step 3 [] 7 57584 0 0 1 [] = none := by
  decide +kernel

theorem step_1602_4 : step 4 [] 7 57584 0 0 1 [] = none := by
  decide +kernel

theorem step_1602_5 : step 5 [] 7 57584 0 0 1 [] = none := by
  decide +kernel

theorem shape_1602 : search 193 [] 7 57584 0 0 1 9 [] =
    (((((search 192 [] 8 57584 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1602]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1602_0, step_1602_1, step_1602_2, step_1602_3, step_1602_4, step_1602_5]

theorem empty_1602 : search 193 [] 7 57584 0 0 1 9 [] = [] := by
  rw [shape_1602]
  rw [empty_1603]
  rfl
