import Conway.Z11Kernel
import Conway.Z11Kernel.E7801
import Conway.Z11Kernel.L7853
import Conway.Z11Kernel.L7854
import Conway.Z11Kernel.E7855

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7800 : rowOpen [2015584] 7 112106 3 9 [3] = true := by
  decide +kernel

theorem step_7800_0 : step 0 [2015584] 7 112106 3 9 5 [3] = some (8, 112106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7800_1 : step 1 [2015584] 7 112106 3 9 5 [3] = some (8, 392042, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_7800_2 : step 2 [2015584] 7 112106 3 9 5 [3] = some (8, 671978, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_7800_3 : step 3 [2015584] 7 112106 3 9 5 [3] = some (8, 951914, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7800_4 : step 4 [2015584] 7 112106 3 9 5 [3] = none := by
  decide +kernel

theorem step_7800_5 : step 5 [2015584] 7 112106 3 9 5 [3] = none := by
  decide +kernel

theorem shape_7800 : search 184 [2015584] 7 112106 3 9 5 9 [3] =
    (((((search 183 [2015584] 8 112106 3 9 5 9 [3] ++ search 183 [2015584] 8 392042 2 8 5 9 [2]) ++ search 183 [2015584] 8 671978 1 5 5 9 [1]) ++ search 183 [2015584] 8 951914 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7800]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7800_0, step_7800_1, step_7800_2, step_7800_3, step_7800_4, step_7800_5]

theorem empty_7800 : search 184 [2015584] 7 112106 3 9 5 9 [3] = [] := by
  rw [shape_7800]
  rw [empty_7801, leaf_7853, leaf_7854, empty_7855]
  rfl
