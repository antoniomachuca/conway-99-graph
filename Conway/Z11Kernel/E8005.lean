import Conway.Z11Kernel
import Conway.Z11Kernel.L8006
import Conway.Z11Kernel.E8007
import Conway.Z11Kernel.L8028
import Conway.Z11Kernel.L8029

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8005 : rowOpen [2015584, 3945674] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_8005_0 : step 0 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_8005_1 : step 1 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8005_2 : step 2 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 5]) := by
  decide +kernel

theorem step_8005_3 : step 3 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 2]) := by
  decide +kernel

theorem step_8005_4 : step 4 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = none := by
  decide +kernel

theorem step_8005_5 : step 5 [2015584, 3945674] 5 2810 9 25 5 [9, 11] = none := by
  decide +kernel

theorem shape_8005 : search 178 [2015584, 3945674] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 3945674] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 3945674] 6 10586 8 24 5 9 [8, 8]) ++ search 177 [2015584, 3945674] 6 18362 7 21 5 9 [7, 5]) ++ search 177 [2015584, 3945674] 6 26138 6 16 5 9 [6, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8005]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8005_0, step_8005_1, step_8005_2, step_8005_3, step_8005_4, step_8005_5]

theorem empty_8005 : search 178 [2015584, 3945674] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_8005]
  rw [leaf_8006, empty_8007, leaf_8028, leaf_8029]
  rfl
