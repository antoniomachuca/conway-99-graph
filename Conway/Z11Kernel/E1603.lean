import Conway.Z11Kernel
import Conway.Z11Kernel.E1604

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1603 : rowOpen [] 8 57584 0 0 [] = true := by
  decide +kernel

theorem step_1603_0 : step 0 [] 8 57584 0 0 0 [] = some (9, 57584, 0, 0, 0, []) := by
  decide +kernel

theorem step_1603_1 : step 1 [] 8 57584 0 0 0 [] = none := by
  decide +kernel

theorem step_1603_2 : step 2 [] 8 57584 0 0 0 [] = none := by
  decide +kernel

theorem step_1603_3 : step 3 [] 8 57584 0 0 0 [] = none := by
  decide +kernel

theorem step_1603_4 : step 4 [] 8 57584 0 0 0 [] = none := by
  decide +kernel

theorem step_1603_5 : step 5 [] 8 57584 0 0 0 [] = none := by
  decide +kernel

theorem shape_1603 : search 192 [] 8 57584 0 0 0 9 [] =
    (((((search 191 [] 9 57584 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1603]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1603_0, step_1603_1, step_1603_2, step_1603_3, step_1603_4, step_1603_5]

theorem empty_1603 : search 192 [] 8 57584 0 0 0 9 [] = [] := by
  rw [shape_1603]
  rw [empty_1604]
  rfl
