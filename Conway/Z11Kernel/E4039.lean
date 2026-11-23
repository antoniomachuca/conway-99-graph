import Conway.Z11Kernel
import Conway.Z11Kernel.L4040
import Conway.Z11Kernel.L4041
import Conway.Z11Kernel.E4042
import Conway.Z11Kernel.L4063
import Conway.Z11Kernel.L4064

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4039 : rowOpen [2015584, 3986714] 5 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_4039_0 : step 0 [2015584, 3986714] 5 650 9 21 5 [9, 15] = some (6, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_4039_1 : step 1 [2015584, 3986714] 5 650 9 21 5 [9, 15] = some (6, 8426, 8, 20, 5, [8, 13]) := by
  decide +kernel

theorem step_4039_2 : step 2 [2015584, 3986714] 5 650 9 21 5 [9, 15] = some (6, 16202, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4039_3 : step 3 [2015584, 3986714] 5 650 9 21 5 [9, 15] = some (6, 23978, 6, 12, 5, [6, 9]) := by
  decide +kernel

theorem step_4039_4 : step 4 [2015584, 3986714] 5 650 9 21 5 [9, 15] = some (6, 31754, 5, 5, 5, [5, 7]) := by
  decide +kernel

theorem step_4039_5 : step 5 [2015584, 3986714] 5 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_4039 : search 178 [2015584, 3986714] 5 650 9 21 5 9 [9, 15] =
    (((((search 177 [2015584, 3986714] 6 650 9 21 5 9 [9, 15] ++ search 177 [2015584, 3986714] 6 8426 8 20 5 9 [8, 13]) ++ search 177 [2015584, 3986714] 6 16202 7 17 5 9 [7, 11]) ++ search 177 [2015584, 3986714] 6 23978 6 12 5 9 [6, 9]) ++ search 177 [2015584, 3986714] 6 31754 5 5 5 9 [5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4039]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4039_0, step_4039_1, step_4039_2, step_4039_3, step_4039_4, step_4039_5]

theorem empty_4039 : search 178 [2015584, 3986714] 5 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_4039]
  rw [leaf_4040, leaf_4041, empty_4042, leaf_4063, leaf_4064]
  rfl
