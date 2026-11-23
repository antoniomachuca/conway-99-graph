import Conway.Z11Kernel
import Conway.Z11Kernel.L2887
import Conway.Z11Kernel.E2888
import Conway.Z11Kernel.L2940
import Conway.Z11Kernel.E2941

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2886 : rowOpen [2015584] 7 164810 4 10 [4] = true := by
  decide +kernel

theorem step_2886_0 : step 0 [2015584] 7 164810 4 10 5 [4] = some (8, 164810, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_2886_1 : step 1 [2015584] 7 164810 4 10 5 [4] = some (8, 444746, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2886_2 : step 2 [2015584] 7 164810 4 10 5 [4] = some (8, 724682, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_2886_3 : step 3 [2015584] 7 164810 4 10 5 [4] = some (8, 1004618, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_2886_4 : step 4 [2015584] 7 164810 4 10 5 [4] = none := by
  decide +kernel

theorem step_2886_5 : step 5 [2015584] 7 164810 4 10 5 [4] = none := by
  decide +kernel

theorem shape_2886 : search 184 [2015584] 7 164810 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 164810 4 10 5 9 [4] ++ search 183 [2015584] 8 444746 3 9 5 9 [3]) ++ search 183 [2015584] 8 724682 2 6 5 9 [2]) ++ search 183 [2015584] 8 1004618 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2886]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2886_0, step_2886_1, step_2886_2, step_2886_3, step_2886_4, step_2886_5]

theorem empty_2886 : search 184 [2015584] 7 164810 4 10 5 9 [4] = [] := by
  rw [shape_2886]
  rw [leaf_2887, empty_2888, leaf_2940, empty_2941]
  rfl
