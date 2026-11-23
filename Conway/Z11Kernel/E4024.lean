import Conway.Z11Kernel
import Conway.Z11Kernel.L4025
import Conway.Z11Kernel.E4026
import Conway.Z11Kernel.E4077
import Conway.Z11Kernel.L4172

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4024 : rowOpen [2015584] 6 20954 5 9 [5] = true := by
  decide +kernel

theorem step_4024_0 : step 0 [2015584] 6 20954 5 9 5 [5] = some (7, 20954, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_4024_1 : step 1 [2015584] 6 20954 5 9 5 [5] = some (7, 67610, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4024_2 : step 2 [2015584] 6 20954 5 9 5 [5] = some (7, 114266, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_4024_3 : step 3 [2015584] 6 20954 5 9 5 [5] = some (7, 160922, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_4024_4 : step 4 [2015584] 6 20954 5 9 5 [5] = none := by
  decide +kernel

theorem step_4024_5 : step 5 [2015584] 6 20954 5 9 5 [5] = none := by
  decide +kernel

theorem shape_4024 : search 185 [2015584] 6 20954 5 9 5 9 [5] =
    (((((search 184 [2015584] 7 20954 5 9 5 9 [5] ++ search 184 [2015584] 7 67610 4 8 5 9 [4]) ++ search 184 [2015584] 7 114266 3 5 5 9 [3]) ++ search 184 [2015584] 7 160922 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4024]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4024_0, step_4024_1, step_4024_2, step_4024_3, step_4024_4, step_4024_5]

theorem empty_4024 : search 185 [2015584] 6 20954 5 9 5 9 [5] = [] := by
  rw [shape_4024]
  rw [leaf_4025, empty_4026, empty_4077, leaf_4172]
  rfl
