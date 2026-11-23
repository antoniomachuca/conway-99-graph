import Conway.Z11Kernel
import Conway.Z11Kernel.L6941
import Conway.Z11Kernel.L6942
import Conway.Z11Kernel.L6943
import Conway.Z11Kernel.E6944
import Conway.Z11Kernel.L6953

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6940 : rowOpen [2015584, 2074034] 7 109298 6 18 [6, 6] = true := by
  decide +kernel

theorem step_6940_0 : step 0 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = some (8, 109298, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_6940_1 : step 1 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = some (8, 389234, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_6940_2 : step 2 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = some (8, 669170, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_6940_3 : step 3 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = some (8, 949106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6940_4 : step 4 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = some (8, 1229042, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_6940_5 : step 5 [2015584, 2074034] 7 109298 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_6940 : search 176 [2015584, 2074034] 7 109298 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2074034] 8 109298 6 18 5 9 [6, 6] ++ search 175 [2015584, 2074034] 8 389234 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2074034] 8 669170 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2074034] 8 949106 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2074034] 8 1229042 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6940]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6940_0, step_6940_1, step_6940_2, step_6940_3, step_6940_4, step_6940_5]

theorem empty_6940 : search 176 [2015584, 2074034] 7 109298 6 18 5 9 [6, 6] = [] := by
  rw [shape_6940]
  rw [leaf_6941, leaf_6942, leaf_6943, empty_6944, leaf_6953]
  rfl
