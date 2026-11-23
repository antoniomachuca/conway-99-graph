import Conway.Z11Kernel
import Conway.Z11Kernel.L7321
import Conway.Z11Kernel.E7322
import Conway.Z11Kernel.L7341

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7320 : rowOpen [2015584, 2669114] 7 74090 4 10 [4, 6] = true := by
  decide +kernel

theorem step_7320_0 : step 0 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = some (8, 74090, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7320_1 : step 1 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = some (8, 354026, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7320_2 : step 2 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = some (8, 633962, 2, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_7320_3 : step 3 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7320_4 : step 4 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7320_5 : step 5 [2015584, 2669114] 7 74090 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_7320 : search 176 [2015584, 2669114] 7 74090 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 2669114] 8 74090 4 10 5 9 [4, 6] ++ search 175 [2015584, 2669114] 8 354026 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2669114] 8 633962 2 6 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7320]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7320_0, step_7320_1, step_7320_2, step_7320_3, step_7320_4, step_7320_5]

theorem empty_7320 : search 176 [2015584, 2669114] 7 74090 4 10 5 9 [4, 6] = [] := by
  rw [shape_7320]
  rw [leaf_7321, empty_7322, leaf_7341]
  rfl
