import Conway.Z11Kernel
import Conway.Z11Kernel.L8109
import Conway.Z11Kernel.L8110
import Conway.Z11Kernel.E8111
import Conway.Z11Kernel.L8124
import Conway.Z11Kernel.L8125

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8108 : rowOpen [2015584, 679754] 6 10586 8 24 [8, 8] = true := by
  decide +kernel

theorem step_8108_0 : step 0 [2015584, 679754] 6 10586 8 24 5 [8, 8] = some (7, 10586, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8108_1 : step 1 [2015584, 679754] 6 10586 8 24 5 [8, 8] = some (7, 57242, 7, 23, 5, [7, 6]) := by
  decide +kernel

theorem step_8108_2 : step 2 [2015584, 679754] 6 10586 8 24 5 [8, 8] = some (7, 103898, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8108_3 : step 3 [2015584, 679754] 6 10586 8 24 5 [8, 8] = some (7, 150554, 5, 15, 5, [5, 2]) := by
  decide +kernel

theorem step_8108_4 : step 4 [2015584, 679754] 6 10586 8 24 5 [8, 8] = some (7, 197210, 4, 8, 5, [4, 0]) := by
  decide +kernel

theorem step_8108_5 : step 5 [2015584, 679754] 6 10586 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_8108 : search 177 [2015584, 679754] 6 10586 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 679754] 7 10586 8 24 5 9 [8, 8] ++ search 176 [2015584, 679754] 7 57242 7 23 5 9 [7, 6]) ++ search 176 [2015584, 679754] 7 103898 6 20 5 9 [6, 4]) ++ search 176 [2015584, 679754] 7 150554 5 15 5 9 [5, 2]) ++ search 176 [2015584, 679754] 7 197210 4 8 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8108]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8108_0, step_8108_1, step_8108_2, step_8108_3, step_8108_4, step_8108_5]

theorem empty_8108 : search 177 [2015584, 679754] 6 10586 8 24 5 9 [8, 8] = [] := by
  rw [shape_8108]
  rw [leaf_8109, leaf_8110, empty_8111, leaf_8124, leaf_8125]
  rfl
