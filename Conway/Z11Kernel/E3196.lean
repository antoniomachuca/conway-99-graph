import Conway.Z11Kernel
import Conway.Z11Kernel.L3197
import Conway.Z11Kernel.E3198
import Conway.Z11Kernel.E3292
import Conway.Z11Kernel.L3386
import Conway.Z11Kernel.E3387

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3196 : rowOpen [2015584] 6 18362 7 21 [7] = true := by
  decide +kernel

theorem step_3196_0 : step 0 [2015584] 6 18362 7 21 5 [7] = some (7, 18362, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_3196_1 : step 1 [2015584] 6 18362 7 21 5 [7] = some (7, 65018, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_3196_2 : step 2 [2015584] 6 18362 7 21 5 [7] = some (7, 111674, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_3196_3 : step 3 [2015584] 6 18362 7 21 5 [7] = some (7, 158330, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_3196_4 : step 4 [2015584] 6 18362 7 21 5 [7] = some (7, 204986, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_3196_5 : step 5 [2015584] 6 18362 7 21 5 [7] = none := by
  decide +kernel

theorem shape_3196 : search 185 [2015584] 6 18362 7 21 5 9 [7] =
    (((((search 184 [2015584] 7 18362 7 21 5 9 [7] ++ search 184 [2015584] 7 65018 6 20 5 9 [6]) ++ search 184 [2015584] 7 111674 5 17 5 9 [5]) ++ search 184 [2015584] 7 158330 4 12 5 9 [4]) ++ search 184 [2015584] 7 204986 3 5 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3196]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3196_0, step_3196_1, step_3196_2, step_3196_3, step_3196_4, step_3196_5]

theorem empty_3196 : search 185 [2015584] 6 18362 7 21 5 9 [7] = [] := by
  rw [shape_3196]
  rw [leaf_3197, empty_3198, empty_3292, leaf_3386, empty_3387]
  rfl
