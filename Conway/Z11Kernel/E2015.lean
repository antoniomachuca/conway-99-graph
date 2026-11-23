import Conway.Z11Kernel
import Conway.Z11Kernel.L2016
import Conway.Z11Kernel.E2017

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2015 : rowOpen [] 7 56258 1 1 [] = true := by
  decide +kernel

theorem step_2015_0 : step 0 [] 7 56258 1 1 1 [] = some (8, 56258, 1, 1, 0, []) := by
  decide +kernel

theorem step_2015_1 : step 1 [] 7 56258 1 1 1 [] = some (8, 336194, 0, 0, 1, []) := by
  decide +kernel

theorem step_2015_2 : step 2 [] 7 56258 1 1 1 [] = none := by
  decide +kernel

theorem step_2015_3 : step 3 [] 7 56258 1 1 1 [] = none := by
  decide +kernel

theorem step_2015_4 : step 4 [] 7 56258 1 1 1 [] = none := by
  decide +kernel

theorem step_2015_5 : step 5 [] 7 56258 1 1 1 [] = none := by
  decide +kernel

theorem shape_2015 : search 193 [] 7 56258 1 1 1 9 [] =
    (((((search 192 [] 8 56258 1 1 0 9 [] ++ search 192 [] 8 336194 0 0 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2015]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2015_0, step_2015_1, step_2015_2, step_2015_3, step_2015_4, step_2015_5]

theorem empty_2015 : search 193 [] 7 56258 1 1 1 9 [] = [] := by
  rw [shape_2015]
  rw [leaf_2016, empty_2017]
  rfl
