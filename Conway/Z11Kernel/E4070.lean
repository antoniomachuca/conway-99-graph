import Conway.Z11Kernel
import Conway.Z11Kernel.L4071
import Conway.Z11Kernel.L4072
import Conway.Z11Kernel.L4073
import Conway.Z11Kernel.L4074
import Conway.Z11Kernel.L4075

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4070 : rowOpen [2015584, 3986714] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_4070_0 : step 0 [2015584, 3986714] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4070_1 : step 1 [2015584, 3986714] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_4070_2 : step 2 [2015584, 3986714] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_4070_3 : step 3 [2015584, 3986714] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_4070_4 : step 4 [2015584, 3986714] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_4070_5 : step 5 [2015584, 3986714] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_4070 : search 180 [2015584, 3986714] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3986714] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3986714] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 3986714] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 3986714] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 3986714] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4070]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4070_0, step_4070_1, step_4070_2, step_4070_3, step_4070_4, step_4070_5]

theorem empty_4070 : search 180 [2015584, 3986714] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_4070]
  rw [leaf_4071, leaf_4072, leaf_4073, leaf_4074, leaf_4075]
  rfl
