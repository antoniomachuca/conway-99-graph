import Conway.Z11Kernel
import Conway.Z11Kernel.L189
import Conway.Z11Kernel.L190
import Conway.Z11Kernel.L191
import Conway.Z11Kernel.L192

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_188 : rowOpen [112014] 5 687 7 15 [10] = true := by
  decide +kernel

theorem step_188_0 : step 0 [112014] 5 687 7 15 5 [10] = some (6, 687, 7, 15, 5, [10]) := by
  decide +kernel

theorem step_188_1 : step 1 [112014] 5 687 7 15 5 [10] = some (6, 8463, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_188_2 : step 2 [112014] 5 687 7 15 5 [10] = some (6, 16239, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_188_3 : step 3 [112014] 5 687 7 15 5 [10] = some (6, 24015, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_188_4 : step 4 [112014] 5 687 7 15 5 [10] = none := by
  decide +kernel

theorem step_188_5 : step 5 [112014] 5 687 7 15 5 [10] = none := by
  decide +kernel

theorem shape_188 : search 186 [112014] 5 687 7 15 5 9 [10] =
    (((((search 185 [112014] 6 687 7 15 5 9 [10] ++ search 185 [112014] 6 8463 6 14 5 9 [8]) ++ search 185 [112014] 6 16239 5 11 5 9 [6]) ++ search 185 [112014] 6 24015 4 6 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_188]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_188_0, step_188_1, step_188_2, step_188_3, step_188_4, step_188_5]

theorem empty_188 : search 186 [112014] 5 687 7 15 5 9 [10] = [] := by
  rw [shape_188]
  rw [leaf_189, leaf_190, leaf_191, leaf_192]
  rfl
