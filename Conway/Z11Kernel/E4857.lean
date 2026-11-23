import Conway.Z11Kernel
import Conway.Z11Kernel.L4858
import Conway.Z11Kernel.L4859
import Conway.Z11Kernel.E4860
import Conway.Z11Kernel.L4875
import Conway.Z11Kernel.L4876

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4857 : rowOpen [2015584, 2443394] 5 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4857_0 : step 0 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = some (6, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4857_1 : step 1 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = some (6, 12098, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_4857_2 : step 2 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = some (6, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4857_3 : step 3 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = some (6, 27650, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_4857_4 : step 4 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = some (6, 35426, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_4857_5 : step 5 [2015584, 2443394] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4857 : search 178 [2015584, 2443394] 5 4322 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 2443394] 6 4322 7 17 5 9 [7, 11] ++ search 177 [2015584, 2443394] 6 12098 6 16 5 9 [6, 9]) ++ search 177 [2015584, 2443394] 6 19874 5 13 5 9 [5, 7]) ++ search 177 [2015584, 2443394] 6 27650 4 8 5 9 [4, 5]) ++ search 177 [2015584, 2443394] 6 35426 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4857]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4857_0, step_4857_1, step_4857_2, step_4857_3, step_4857_4, step_4857_5]

theorem empty_4857 : search 178 [2015584, 2443394] 5 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4857]
  rw [leaf_4858, leaf_4859, empty_4860, leaf_4875, leaf_4876]
  rfl
