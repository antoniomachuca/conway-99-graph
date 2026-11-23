import Conway.Z11Kernel
import Conway.Z11Kernel.L3271
import Conway.Z11Kernel.L3272
import Conway.Z11Kernel.L3273
import Conway.Z11Kernel.L3274
import Conway.Z11Kernel.L3275

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3270 : rowOpen [2015584, 4543994, 3517994] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3270_0 : step 0 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3270_1 : step 1 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_3270_2 : step 2 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 15, 13]) := by
  decide +kernel

theorem step_3270_3 : step 3 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 13, 11]) := by
  decide +kernel

theorem step_3270_4 : step 4 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 11, 9]) := by
  decide +kernel

theorem step_3270_5 : step 5 [2015584, 4543994, 3517994] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3270 : search 172 [2015584, 4543994, 3517994] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 4543994, 3517994] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 4543994, 3517994] 5 1411 8 22 5 9 [8, 17, 15]) ++ search 171 [2015584, 4543994, 3517994] 5 2707 7 19 5 9 [7, 15, 13]) ++ search 171 [2015584, 4543994, 3517994] 5 4003 6 14 5 9 [6, 13, 11]) ++ search 171 [2015584, 4543994, 3517994] 5 5299 5 7 5 9 [5, 11, 9]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3270]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3270_0, step_3270_1, step_3270_2, step_3270_3, step_3270_4, step_3270_5]

theorem empty_3270 : search 172 [2015584, 4543994, 3517994] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3270]
  rw [leaf_3271, leaf_3272, leaf_3273, leaf_3274, leaf_3275]
  rfl
