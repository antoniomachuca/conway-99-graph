import Conway.Z11Kernel
import Conway.Z11Kernel.L991
import Conway.Z11Kernel.E992

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_990 : rowOpen [] 6 18672 2 2 [] = true := by
  decide +kernel

theorem step_990_0 : step 0 [] 6 18672 2 2 2 [] = some (7, 18672, 2, 2, 0, []) := by
  decide +kernel

theorem step_990_1 : step 1 [] 6 18672 2 2 2 [] = some (7, 65328, 1, 1, 1, []) := by
  decide +kernel

theorem step_990_2 : step 2 [] 6 18672 2 2 2 [] = none := by
  decide +kernel

theorem step_990_3 : step 3 [] 6 18672 2 2 2 [] = none := by
  decide +kernel

theorem step_990_4 : step 4 [] 6 18672 2 2 2 [] = none := by
  decide +kernel

theorem step_990_5 : step 5 [] 6 18672 2 2 2 [] = none := by
  decide +kernel

theorem shape_990 : search 194 [] 6 18672 2 2 2 9 [] =
    (((((search 193 [] 7 18672 2 2 0 9 [] ++ search 193 [] 7 65328 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_990]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_990_0, step_990_1, step_990_2, step_990_3, step_990_4, step_990_5]

theorem empty_990 : search 194 [] 6 18672 2 2 2 9 [] = [] := by
  rw [shape_990]
  rw [leaf_991, empty_992]
  rfl
