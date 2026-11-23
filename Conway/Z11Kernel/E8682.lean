import Conway.Z11Kernel
import Conway.Z11Kernel.L8683
import Conway.Z11Kernel.E8684
import Conway.Z11Kernel.E8708

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8682 : rowOpen [2015584] 7 104546 3 5 [3] = true := by
  decide +kernel

theorem step_8682_0 : step 0 [2015584] 7 104546 3 5 5 [3] = some (8, 104546, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_8682_1 : step 1 [2015584] 7 104546 3 5 5 [3] = some (8, 384482, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8682_2 : step 2 [2015584] 7 104546 3 5 5 [3] = some (8, 664418, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8682_3 : step 3 [2015584] 7 104546 3 5 5 [3] = none := by
  decide +kernel

theorem step_8682_4 : step 4 [2015584] 7 104546 3 5 5 [3] = none := by
  decide +kernel

theorem step_8682_5 : step 5 [2015584] 7 104546 3 5 5 [3] = none := by
  decide +kernel

theorem shape_8682 : search 184 [2015584] 7 104546 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 104546 3 5 5 9 [3] ++ search 183 [2015584] 8 384482 2 4 5 9 [2]) ++ search 183 [2015584] 8 664418 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8682]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8682_0, step_8682_1, step_8682_2, step_8682_3, step_8682_4, step_8682_5]

theorem empty_8682 : search 184 [2015584] 7 104546 3 5 5 9 [3] = [] := by
  rw [shape_8682]
  rw [leaf_8683, empty_8684, empty_8708]
  rfl
