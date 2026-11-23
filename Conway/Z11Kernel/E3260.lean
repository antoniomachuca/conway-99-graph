import Conway.Z11Kernel
import Conway.Z11Kernel.L3261
import Conway.Z11Kernel.L3262
import Conway.Z11Kernel.L3263
import Conway.Z11Kernel.E3264

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3260 : rowOpen [2015584, 4543994] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3260_0 : step 0 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3260_1 : step 1 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_3260_2 : step 2 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = some (7, 112106, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3260_3 : step 3 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = some (7, 158762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3260_4 : step 4 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3260_5 : step 5 [2015584, 4543994] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3260 : search 177 [2015584, 4543994] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 4543994] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 4543994] 7 65450 4 12 5 9 [4, 6]) ++ search 176 [2015584, 4543994] 7 112106 3 9 5 9 [3, 5]) ++ search 176 [2015584, 4543994] 7 158762 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3260]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3260_0, step_3260_1, step_3260_2, step_3260_3, step_3260_4, step_3260_5]

theorem empty_3260 : search 177 [2015584, 4543994] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3260]
  rw [leaf_3261, leaf_3262, leaf_3263, empty_3264]
  rfl
