import Conway.Z11Kernel
import Conway.Z11Kernel.L8510
import Conway.Z11Kernel.L8511
import Conway.Z11Kernel.L8512
import Conway.Z11Kernel.E8513
import Conway.Z11Kernel.L8531
import Conway.Z11Kernel.L8532

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8509 : rowOpen [2015584, 2034074] 6 9290 9 27 [9, 9] = true := by
  decide +kernel

theorem step_8509_0 : step 0 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 9290, 9, 27, 5, [9, 9]) := by
  decide +kernel

theorem step_8509_1 : step 1 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 55946, 8, 26, 5, [8, 8]) := by
  decide +kernel

theorem step_8509_2 : step 2 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 102602, 7, 23, 5, [7, 7]) := by
  decide +kernel

theorem step_8509_3 : step 3 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 149258, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_8509_4 : step 4 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 195914, 5, 11, 5, [5, 5]) := by
  decide +kernel

theorem step_8509_5 : step 5 [2015584, 2034074] 6 9290 9 27 5 [9, 9] = some (7, 242570, 4, 2, 5, [4, 4]) := by
  decide +kernel

theorem shape_8509 : search 177 [2015584, 2034074] 6 9290 9 27 5 9 [9, 9] =
    (((((search 176 [2015584, 2034074] 7 9290 9 27 5 9 [9, 9] ++ search 176 [2015584, 2034074] 7 55946 8 26 5 9 [8, 8]) ++ search 176 [2015584, 2034074] 7 102602 7 23 5 9 [7, 7]) ++ search 176 [2015584, 2034074] 7 149258 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2034074] 7 195914 5 11 5 9 [5, 5]) ++ search 176 [2015584, 2034074] 7 242570 4 2 5 9 [4, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8509]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8509_0, step_8509_1, step_8509_2, step_8509_3, step_8509_4, step_8509_5]

theorem empty_8509 : search 177 [2015584, 2034074] 6 9290 9 27 5 9 [9, 9] = [] := by
  rw [shape_8509]
  rw [leaf_8510, leaf_8511, leaf_8512, empty_8513, leaf_8531, leaf_8532]
  rfl
