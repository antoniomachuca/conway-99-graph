import Conway.Z11Kernel
import Conway.Z11Kernel.L3987
import Conway.Z11Kernel.L3988
import Conway.Z11Kernel.L3989
import Conway.Z11Kernel.E3990
import Conway.Z11Kernel.L4010

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3986 : rowOpen [2015584, 4025594] 5 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3986_0 : step 0 [2015584, 4025594] 5 650 9 21 5 [9, 15] = some (6, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3986_1 : step 1 [2015584, 4025594] 5 650 9 21 5 [9, 15] = some (6, 8426, 8, 20, 5, [8, 14]) := by
  decide +kernel

theorem step_3986_2 : step 2 [2015584, 4025594] 5 650 9 21 5 [9, 15] = some (6, 16202, 7, 17, 5, [7, 13]) := by
  decide +kernel

theorem step_3986_3 : step 3 [2015584, 4025594] 5 650 9 21 5 [9, 15] = some (6, 23978, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_3986_4 : step 4 [2015584, 4025594] 5 650 9 21 5 [9, 15] = some (6, 31754, 5, 5, 5, [5, 11]) := by
  decide +kernel

theorem step_3986_5 : step 5 [2015584, 4025594] 5 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3986 : search 178 [2015584, 4025594] 5 650 9 21 5 9 [9, 15] =
    (((((search 177 [2015584, 4025594] 6 650 9 21 5 9 [9, 15] ++ search 177 [2015584, 4025594] 6 8426 8 20 5 9 [8, 14]) ++ search 177 [2015584, 4025594] 6 16202 7 17 5 9 [7, 13]) ++ search 177 [2015584, 4025594] 6 23978 6 12 5 9 [6, 12]) ++ search 177 [2015584, 4025594] 6 31754 5 5 5 9 [5, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3986]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3986_0, step_3986_1, step_3986_2, step_3986_3, step_3986_4, step_3986_5]

theorem empty_3986 : search 178 [2015584, 4025594] 5 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3986]
  rw [leaf_3987, leaf_3988, leaf_3989, empty_3990, leaf_4010]
  rfl
