import Conway.Z11Kernel
import Conway.Z11Kernel.E22

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_21 : rowOpen [] 7 112014 0 0 [] = true := by
  decide +kernel

theorem step_21_0 : step 0 [] 7 112014 0 0 2 [] = some (8, 112014, 0, 0, 0, []) := by
  decide +kernel

theorem step_21_1 : step 1 [] 7 112014 0 0 2 [] = none := by
  decide +kernel

theorem step_21_2 : step 2 [] 7 112014 0 0 2 [] = none := by
  decide +kernel

theorem step_21_3 : step 3 [] 7 112014 0 0 2 [] = none := by
  decide +kernel

theorem step_21_4 : step 4 [] 7 112014 0 0 2 [] = none := by
  decide +kernel

theorem step_21_5 : step 5 [] 7 112014 0 0 2 [] = none := by
  decide +kernel

theorem shape_21 : search 193 [] 7 112014 0 0 2 9 [] =
    (((((search 192 [] 8 112014 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_21]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_21_0, step_21_1, step_21_2, step_21_3, step_21_4, step_21_5]

theorem empty_21 : search 193 [] 7 112014 0 0 2 9 [] = [] := by
  rw [shape_21]
  rw [empty_22]
  rfl
