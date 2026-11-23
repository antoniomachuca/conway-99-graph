import Conway.Z11Kernel
import Conway.Z11Kernel.E4039
import Conway.Z11Kernel.L4065
import Conway.Z11Kernel.L4066
import Conway.Z11Kernel.L4067

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4038 : rowOpen [2015584, 3986714] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_4038_0 : step 0 [2015584, 3986714] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_4038_1 : step 1 [2015584, 3986714] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 11]) := by
  decide +kernel

theorem step_4038_2 : step 2 [2015584, 3986714] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 7]) := by
  decide +kernel

theorem step_4038_3 : step 3 [2015584, 3986714] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 3]) := by
  decide +kernel

theorem step_4038_4 : step 4 [2015584, 3986714] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem step_4038_5 : step 5 [2015584, 3986714] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_4038 : search 179 [2015584, 3986714] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 3986714] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 3986714] 5 1946 8 20 5 9 [8, 11]) ++ search 178 [2015584, 3986714] 5 3242 7 17 5 9 [7, 7]) ++ search 178 [2015584, 3986714] 5 4538 6 12 5 9 [6, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4038]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4038_0, step_4038_1, step_4038_2, step_4038_3, step_4038_4, step_4038_5]

theorem empty_4038 : search 179 [2015584, 3986714] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_4038]
  rw [empty_4039, leaf_4065, leaf_4066, leaf_4067]
  rfl
