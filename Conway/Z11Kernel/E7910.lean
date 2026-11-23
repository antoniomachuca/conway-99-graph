import Conway.Z11Kernel
import Conway.Z11Kernel.L7911
import Conway.Z11Kernel.L7912
import Conway.Z11Kernel.E7913
import Conway.Z11Kernel.L7934
import Conway.Z11Kernel.L7935
import Conway.Z11Kernel.L7936

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7910 : rowOpen [2015584, 3517994] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7910_0 : step 0 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7910_1 : step 1 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 9]) := by
  decide +kernel

theorem step_7910_2 : step 2 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7910_3 : step 3 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 5]) := by
  decide +kernel

theorem step_7910_4 : step 4 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 3]) := by
  decide +kernel

theorem step_7910_5 : step 5 [2015584, 3517994] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 1]) := by
  decide +kernel

theorem shape_7910 : search 178 [2015584, 3517994] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 3517994] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 3517994] 6 10586 8 24 5 9 [8, 9]) ++ search 177 [2015584, 3517994] 6 18362 7 21 5 9 [7, 7]) ++ search 177 [2015584, 3517994] 6 26138 6 16 5 9 [6, 5]) ++ search 177 [2015584, 3517994] 6 33914 5 9 5 9 [5, 3]) ++ search 177 [2015584, 3517994] 6 41690 4 0 5 9 [4, 1]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7910]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7910_0, step_7910_1, step_7910_2, step_7910_3, step_7910_4, step_7910_5]

theorem empty_7910 : search 178 [2015584, 3517994] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7910]
  rw [leaf_7911, leaf_7912, empty_7913, leaf_7934, leaf_7935, leaf_7936]
  rfl
