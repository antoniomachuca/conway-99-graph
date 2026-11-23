import Conway.Z11Kernel
import Conway.Z11Kernel.L4862
import Conway.Z11Kernel.L4863
import Conway.Z11Kernel.E4864
import Conway.Z11Kernel.L4873

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4861 : rowOpen [2015584, 2443394] 7 19874 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4861_0 : step 0 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = some (8, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4861_1 : step 1 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = some (8, 299810, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_4861_2 : step 2 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = some (8, 579746, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4861_3 : step 3 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = some (8, 859682, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_4861_4 : step 4 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4861_5 : step 5 [2015584, 2443394] 7 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4861 : search 176 [2015584, 2443394] 7 19874 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2443394] 8 19874 5 13 5 9 [5, 7] ++ search 175 [2015584, 2443394] 8 299810 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2443394] 8 579746 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2443394] 8 859682 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4861]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4861_0, step_4861_1, step_4861_2, step_4861_3, step_4861_4, step_4861_5]

theorem empty_4861 : search 176 [2015584, 2443394] 7 19874 5 13 5 9 [5, 7] = [] := by
  rw [shape_4861]
  rw [leaf_4862, leaf_4863, empty_4864, leaf_4873]
  rfl
