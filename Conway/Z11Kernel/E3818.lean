import Conway.Z11Kernel
import Conway.Z11Kernel.L3819
import Conway.Z11Kernel.L3820
import Conway.Z11Kernel.L3821
import Conway.Z11Kernel.E3822
import Conway.Z11Kernel.L3843

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3818 : rowOpen [2015584, 5392874] 6 9722 7 19 [7, 9] = true := by
  decide +kernel

theorem step_3818_0 : step 0 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = some (7, 9722, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_3818_1 : step 1 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = some (7, 56378, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_3818_2 : step 2 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = some (7, 103034, 5, 15, 5, [5, 7]) := by
  decide +kernel

theorem step_3818_3 : step 3 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = some (7, 149690, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3818_4 : step 4 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = some (7, 196346, 3, 3, 5, [3, 5]) := by
  decide +kernel

theorem step_3818_5 : step 5 [2015584, 5392874] 6 9722 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_3818 : search 177 [2015584, 5392874] 6 9722 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 5392874] 7 9722 7 19 5 9 [7, 9] ++ search 176 [2015584, 5392874] 7 56378 6 18 5 9 [6, 8]) ++ search 176 [2015584, 5392874] 7 103034 5 15 5 9 [5, 7]) ++ search 176 [2015584, 5392874] 7 149690 4 10 5 9 [4, 6]) ++ search 176 [2015584, 5392874] 7 196346 3 3 5 9 [3, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3818]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3818_0, step_3818_1, step_3818_2, step_3818_3, step_3818_4, step_3818_5]

theorem empty_3818 : search 177 [2015584, 5392874] 6 9722 7 19 5 9 [7, 9] = [] := by
  rw [shape_3818]
  rw [leaf_3819, leaf_3820, leaf_3821, empty_3822, leaf_3843]
  rfl
