import Conway.Z11Kernel
import Conway.Z11Kernel.L4043
import Conway.Z11Kernel.L4044
import Conway.Z11Kernel.L4045
import Conway.Z11Kernel.E4046
import Conway.Z11Kernel.L4062

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4042 : rowOpen [2015584, 3986714] 6 16202 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4042_0 : step 0 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = some (7, 16202, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4042_1 : step 1 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = some (7, 62858, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_4042_2 : step 2 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = some (7, 109514, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_4042_3 : step 3 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = some (7, 156170, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4042_4 : step 4 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = some (7, 202826, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_4042_5 : step 5 [2015584, 3986714] 6 16202 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4042 : search 177 [2015584, 3986714] 6 16202 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3986714] 7 16202 7 17 5 9 [7, 11] ++ search 176 [2015584, 3986714] 7 62858 6 16 5 9 [6, 10]) ++ search 176 [2015584, 3986714] 7 109514 5 13 5 9 [5, 9]) ++ search 176 [2015584, 3986714] 7 156170 4 8 5 9 [4, 8]) ++ search 176 [2015584, 3986714] 7 202826 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4042]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4042_0, step_4042_1, step_4042_2, step_4042_3, step_4042_4, step_4042_5]

theorem empty_4042 : search 177 [2015584, 3986714] 6 16202 7 17 5 9 [7, 11] = [] := by
  rw [shape_4042]
  rw [leaf_4043, leaf_4044, leaf_4045, empty_4046, leaf_4062]
  rfl
