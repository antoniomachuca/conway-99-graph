import Conway.Z11Kernel
import Conway.Z11Kernel.L3255
import Conway.Z11Kernel.L3256
import Conway.Z11Kernel.E3257
import Conway.Z11Kernel.L3281
import Conway.Z11Kernel.L3282

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3254 : rowOpen [2015584, 4543994] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3254_0 : step 0 [2015584, 4543994] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3254_1 : step 1 [2015584, 4543994] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 13]) := by
  decide +kernel

theorem step_3254_2 : step 2 [2015584, 4543994] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3254_3 : step 3 [2015584, 4543994] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 9]) := by
  decide +kernel

theorem step_3254_4 : step 4 [2015584, 4543994] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 7]) := by
  decide +kernel

theorem step_3254_5 : step 5 [2015584, 4543994] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3254 : search 179 [2015584, 4543994] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 4543994] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 4543994] 5 1946 8 20 5 9 [8, 13]) ++ search 178 [2015584, 4543994] 5 3242 7 17 5 9 [7, 11]) ++ search 178 [2015584, 4543994] 5 4538 6 12 5 9 [6, 9]) ++ search 178 [2015584, 4543994] 5 5834 5 5 5 9 [5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3254]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3254_0, step_3254_1, step_3254_2, step_3254_3, step_3254_4, step_3254_5]

theorem empty_3254 : search 179 [2015584, 4543994] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3254]
  rw [leaf_3255, leaf_3256, empty_3257, leaf_3281, leaf_3282]
  rfl
