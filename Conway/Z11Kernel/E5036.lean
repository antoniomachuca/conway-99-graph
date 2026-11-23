import Conway.Z11Kernel
import Conway.Z11Kernel.L5037
import Conway.Z11Kernel.L5038
import Conway.Z11Kernel.L5039
import Conway.Z11Kernel.E5040
import Conway.Z11Kernel.L5082

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5036 : rowOpen [2015584] 7 96338 6 18 [6] = true := by
  decide +kernel

theorem step_5036_0 : step 0 [2015584] 7 96338 6 18 5 [6] = some (8, 96338, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_5036_1 : step 1 [2015584] 7 96338 6 18 5 [6] = some (8, 376274, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5036_2 : step 2 [2015584] 7 96338 6 18 5 [6] = some (8, 656210, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_5036_3 : step 3 [2015584] 7 96338 6 18 5 [6] = some (8, 936146, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5036_4 : step 4 [2015584] 7 96338 6 18 5 [6] = some (8, 1216082, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_5036_5 : step 5 [2015584] 7 96338 6 18 5 [6] = none := by
  decide +kernel

theorem shape_5036 : search 184 [2015584] 7 96338 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 96338 6 18 5 9 [6] ++ search 183 [2015584] 8 376274 5 17 5 9 [5]) ++ search 183 [2015584] 8 656210 4 14 5 9 [4]) ++ search 183 [2015584] 8 936146 3 9 5 9 [3]) ++ search 183 [2015584] 8 1216082 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5036]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5036_0, step_5036_1, step_5036_2, step_5036_3, step_5036_4, step_5036_5]

theorem empty_5036 : search 184 [2015584] 7 96338 6 18 5 9 [6] = [] := by
  rw [shape_5036]
  rw [leaf_5037, leaf_5038, leaf_5039, empty_5040, leaf_5082]
  rfl
