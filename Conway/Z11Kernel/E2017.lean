import Conway.Z11Kernel
import Conway.Z11Kernel.E2018

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2017 : rowOpen [] 8 336194 0 0 [] = true := by
  decide +kernel

theorem step_2017_0 : step 0 [] 8 336194 0 0 1 [] = some (9, 336194, 0, 0, 0, []) := by
  decide +kernel

theorem step_2017_1 : step 1 [] 8 336194 0 0 1 [] = none := by
  decide +kernel

theorem step_2017_2 : step 2 [] 8 336194 0 0 1 [] = none := by
  decide +kernel

theorem step_2017_3 : step 3 [] 8 336194 0 0 1 [] = none := by
  decide +kernel

theorem step_2017_4 : step 4 [] 8 336194 0 0 1 [] = none := by
  decide +kernel

theorem step_2017_5 : step 5 [] 8 336194 0 0 1 [] = none := by
  decide +kernel

theorem shape_2017 : search 192 [] 8 336194 0 0 1 9 [] =
    (((((search 191 [] 9 336194 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2017]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2017_0, step_2017_1, step_2017_2, step_2017_3, step_2017_4, step_2017_5]

theorem empty_2017 : search 192 [] 8 336194 0 0 1 9 [] = [] := by
  rw [shape_2017]
  rw [empty_2018]
  rfl
