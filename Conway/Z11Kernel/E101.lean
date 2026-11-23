import Conway.Z11Kernel
import Conway.Z11Kernel.L102
import Conway.Z11Kernel.L103
import Conway.Z11Kernel.L104
import Conway.Z11Kernel.E105

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_101 : rowOpen [112014] 6 11919 5 13 [6] = true := by
  decide +kernel

theorem step_101_0 : step 0 [112014] 6 11919 5 13 5 [6] = some (7, 11919, 5, 13, 5, [6]) := by
  decide +kernel

theorem step_101_1 : step 1 [112014] 6 11919 5 13 5 [6] = some (7, 58575, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_101_2 : step 2 [112014] 6 11919 5 13 5 [6] = some (7, 105231, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_101_3 : step 3 [112014] 6 11919 5 13 5 [6] = some (7, 151887, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_101_4 : step 4 [112014] 6 11919 5 13 5 [6] = none := by
  decide +kernel

theorem step_101_5 : step 5 [112014] 6 11919 5 13 5 [6] = none := by
  decide +kernel

theorem shape_101 : search 185 [112014] 6 11919 5 13 5 9 [6] =
    (((((search 184 [112014] 7 11919 5 13 5 9 [6] ++ search 184 [112014] 7 58575 4 12 5 9 [4]) ++ search 184 [112014] 7 105231 3 9 5 9 [2]) ++ search 184 [112014] 7 151887 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_101]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_101_0, step_101_1, step_101_2, step_101_3, step_101_4, step_101_5]

theorem empty_101 : search 185 [112014] 6 11919 5 13 5 9 [6] = [] := by
  rw [shape_101]
  rw [leaf_102, leaf_103, leaf_104, empty_105]
  rfl
