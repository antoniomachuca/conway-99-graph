import Conway.Z11Kernel
import Conway.Z11Kernel.L6938
import Conway.Z11Kernel.L6939
import Conway.Z11Kernel.E6940
import Conway.Z11Kernel.L6954
import Conway.Z11Kernel.L6955

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6937 : rowOpen [2015584, 2074034] 6 15986 8 22 [8, 10] = true := by
  decide +kernel

theorem step_6937_0 : step 0 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = some (7, 15986, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6937_1 : step 1 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = some (7, 62642, 7, 21, 5, [7, 8]) := by
  decide +kernel

theorem step_6937_2 : step 2 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = some (7, 109298, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_6937_3 : step 3 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = some (7, 155954, 5, 13, 5, [5, 4]) := by
  decide +kernel

theorem step_6937_4 : step 4 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = some (7, 202610, 4, 6, 5, [4, 2]) := by
  decide +kernel

theorem step_6937_5 : step 5 [2015584, 2074034] 6 15986 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_6937 : search 177 [2015584, 2074034] 6 15986 8 22 5 9 [8, 10] =
    (((((search 176 [2015584, 2074034] 7 15986 8 22 5 9 [8, 10] ++ search 176 [2015584, 2074034] 7 62642 7 21 5 9 [7, 8]) ++ search 176 [2015584, 2074034] 7 109298 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2074034] 7 155954 5 13 5 9 [5, 4]) ++ search 176 [2015584, 2074034] 7 202610 4 6 5 9 [4, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6937]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6937_0, step_6937_1, step_6937_2, step_6937_3, step_6937_4, step_6937_5]

theorem empty_6937 : search 177 [2015584, 2074034] 6 15986 8 22 5 9 [8, 10] = [] := by
  rw [shape_6937]
  rw [leaf_6938, leaf_6939, empty_6940, leaf_6954, leaf_6955]
  rfl
