import Conway.Z11Kernel
import Conway.Z11Kernel.L7819
import Conway.Z11Kernel.L7820
import Conway.Z11Kernel.L7821
import Conway.Z11Kernel.L7822
import Conway.Z11Kernel.E7823

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7818 : rowOpen [2015584, 5150954] 7 111674 5 17 [5, 3] = true := by
  decide +kernel

theorem step_7818_0 : step 0 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = some (8, 111674, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_7818_1 : step 1 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = some (8, 391610, 4, 16, 5, [4, 3]) := by
  decide +kernel

theorem step_7818_2 : step 2 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = some (8, 671546, 3, 13, 5, [3, 3]) := by
  decide +kernel

theorem step_7818_3 : step 3 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = some (8, 951482, 2, 8, 5, [2, 3]) := by
  decide +kernel

theorem step_7818_4 : step 4 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = some (8, 1231418, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7818_5 : step 5 [2015584, 5150954] 7 111674 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_7818 : search 176 [2015584, 5150954] 7 111674 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 5150954] 8 111674 5 17 5 9 [5, 3] ++ search 175 [2015584, 5150954] 8 391610 4 16 5 9 [4, 3]) ++ search 175 [2015584, 5150954] 8 671546 3 13 5 9 [3, 3]) ++ search 175 [2015584, 5150954] 8 951482 2 8 5 9 [2, 3]) ++ search 175 [2015584, 5150954] 8 1231418 1 1 5 9 [1, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7818]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7818_0, step_7818_1, step_7818_2, step_7818_3, step_7818_4, step_7818_5]

theorem empty_7818 : search 176 [2015584, 5150954] 7 111674 5 17 5 9 [5, 3] = [] := by
  rw [shape_7818]
  rw [leaf_7819, leaf_7820, leaf_7821, leaf_7822, empty_7823]
  rfl
