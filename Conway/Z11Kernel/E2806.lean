import Conway.Z11Kernel
import Conway.Z11Kernel.E2807
import Conway.Z11Kernel.L2813
import Conway.Z11Kernel.L2814

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2806 : rowOpen [2015584, 4122794, 3939194] 3 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_2806_0 : step 0 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = some (4, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_2806_1 : step 1 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_2806_2 : step 2 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = some (4, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_2806_3 : step 3 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_2806_4 : step 4 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = some (4, 979, 5, 3, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_2806_5 : step 5 [2015584, 4122794, 3939194] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_2806 : search 173 [2015584, 4122794, 3939194] 3 115 9 23 5 9 [9, 19, 17] =
    (((((search 172 [2015584, 4122794, 3939194] 4 115 9 23 5 9 [9, 19, 17] ++ []) ++ search 172 [2015584, 4122794, 3939194] 4 547 7 17 5 9 [7, 17, 11]) ++ []) ++ search 172 [2015584, 4122794, 3939194] 4 979 5 3 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2806]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2806_0, step_2806_1, step_2806_2, step_2806_3, step_2806_4, step_2806_5]

theorem empty_2806 : search 173 [2015584, 4122794, 3939194] 3 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_2806]
  rw [empty_2807, leaf_2813, leaf_2814]
  rfl
