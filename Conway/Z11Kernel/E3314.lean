import Conway.Z11Kernel
import Conway.Z11Kernel.L3315
import Conway.Z11Kernel.L3316
import Conway.Z11Kernel.L3317
import Conway.Z11Kernel.E3318

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3314 : rowOpen [2015584, 7110074] 7 112106 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3314_0 : step 0 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = some (8, 112106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3314_1 : step 1 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = some (8, 392042, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3314_2 : step 2 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = some (8, 671978, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3314_3 : step 3 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = some (8, 951914, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3314_4 : step 4 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3314_5 : step 5 [2015584, 7110074] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3314 : search 176 [2015584, 7110074] 7 112106 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 7110074] 8 112106 3 9 5 9 [3, 3] ++ search 175 [2015584, 7110074] 8 392042 2 8 5 9 [2, 2]) ++ search 175 [2015584, 7110074] 8 671978 1 5 5 9 [1, 1]) ++ search 175 [2015584, 7110074] 8 951914 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3314]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3314_0, step_3314_1, step_3314_2, step_3314_3, step_3314_4, step_3314_5]

theorem empty_3314 : search 176 [2015584, 7110074] 7 112106 3 9 5 9 [3, 3] = [] := by
  rw [shape_3314]
  rw [leaf_3315, leaf_3316, leaf_3317, empty_3318]
  rfl
