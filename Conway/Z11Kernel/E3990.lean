import Conway.Z11Kernel
import Conway.Z11Kernel.L3991
import Conway.Z11Kernel.L3992
import Conway.Z11Kernel.E3993
import Conway.Z11Kernel.L4009

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3990 : rowOpen [2015584, 4025594] 6 23978 6 12 [6, 12] = true := by
  decide +kernel

theorem step_3990_0 : step 0 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = some (7, 23978, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_3990_1 : step 1 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = some (7, 70634, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_3990_2 : step 2 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = some (7, 117290, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3990_3 : step 3 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = some (7, 163946, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_3990_4 : step 4 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_3990_5 : step 5 [2015584, 4025594] 6 23978 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_3990 : search 177 [2015584, 4025594] 6 23978 6 12 5 9 [6, 12] =
    (((((search 176 [2015584, 4025594] 7 23978 6 12 5 9 [6, 12] ++ search 176 [2015584, 4025594] 7 70634 5 11 5 9 [5, 10]) ++ search 176 [2015584, 4025594] 7 117290 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4025594] 7 163946 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3990]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3990_0, step_3990_1, step_3990_2, step_3990_3, step_3990_4, step_3990_5]

theorem empty_3990 : search 177 [2015584, 4025594] 6 23978 6 12 5 9 [6, 12] = [] := by
  rw [shape_3990]
  rw [leaf_3991, leaf_3992, empty_3993, leaf_4009]
  rfl
