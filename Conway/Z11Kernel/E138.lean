import Conway.Z11Kernel
import Conway.Z11Kernel.L139
import Conway.Z11Kernel.E140
import Conway.Z11Kernel.L154
import Conway.Z11Kernel.L155
import Conway.Z11Kernel.E156

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_138 : rowOpen [112014] 5 1767 7 19 [10] = true := by
  decide +kernel

theorem step_138_0 : step 0 [112014] 5 1767 7 19 5 [10] = some (6, 1767, 7, 19, 5, [10]) := by
  decide +kernel

theorem step_138_1 : step 1 [112014] 5 1767 7 19 5 [10] = some (6, 9543, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_138_2 : step 2 [112014] 5 1767 7 19 5 [10] = some (6, 17319, 5, 15, 5, [6]) := by
  decide +kernel

theorem step_138_3 : step 3 [112014] 5 1767 7 19 5 [10] = some (6, 25095, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_138_4 : step 4 [112014] 5 1767 7 19 5 [10] = some (6, 32871, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_138_5 : step 5 [112014] 5 1767 7 19 5 [10] = none := by
  decide +kernel

theorem shape_138 : search 186 [112014] 5 1767 7 19 5 9 [10] =
    (((((search 185 [112014] 6 1767 7 19 5 9 [10] ++ search 185 [112014] 6 9543 6 18 5 9 [8]) ++ search 185 [112014] 6 17319 5 15 5 9 [6]) ++ search 185 [112014] 6 25095 4 10 5 9 [4]) ++ search 185 [112014] 6 32871 3 3 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_138]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_138_0, step_138_1, step_138_2, step_138_3, step_138_4, step_138_5]

theorem empty_138 : search 186 [112014] 5 1767 7 19 5 9 [10] = [] := by
  rw [shape_138]
  rw [leaf_139, empty_140, leaf_154, leaf_155, empty_156]
  rfl
