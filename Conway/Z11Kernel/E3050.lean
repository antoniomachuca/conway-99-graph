import Conway.Z11Kernel
import Conway.Z11Kernel.L3051
import Conway.Z11Kernel.L3052
import Conway.Z11Kernel.E3053
import Conway.Z11Kernel.L3145
import Conway.Z11Kernel.E3146

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3050 : rowOpen [2015584] 6 10586 8 24 [8] = true := by
  decide +kernel

theorem step_3050_0 : step 0 [2015584] 6 10586 8 24 5 [8] = some (7, 10586, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_3050_1 : step 1 [2015584] 6 10586 8 24 5 [8] = some (7, 57242, 7, 23, 5, [7]) := by
  decide +kernel

theorem step_3050_2 : step 2 [2015584] 6 10586 8 24 5 [8] = some (7, 103898, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_3050_3 : step 3 [2015584] 6 10586 8 24 5 [8] = some (7, 150554, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_3050_4 : step 4 [2015584] 6 10586 8 24 5 [8] = some (7, 197210, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_3050_5 : step 5 [2015584] 6 10586 8 24 5 [8] = none := by
  decide +kernel

theorem shape_3050 : search 185 [2015584] 6 10586 8 24 5 9 [8] =
    (((((search 184 [2015584] 7 10586 8 24 5 9 [8] ++ search 184 [2015584] 7 57242 7 23 5 9 [7]) ++ search 184 [2015584] 7 103898 6 20 5 9 [6]) ++ search 184 [2015584] 7 150554 5 15 5 9 [5]) ++ search 184 [2015584] 7 197210 4 8 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3050]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3050_0, step_3050_1, step_3050_2, step_3050_3, step_3050_4, step_3050_5]

theorem empty_3050 : search 185 [2015584] 6 10586 8 24 5 9 [8] = [] := by
  rw [shape_3050]
  rw [leaf_3051, leaf_3052, empty_3053, leaf_3145, empty_3146]
  rfl
