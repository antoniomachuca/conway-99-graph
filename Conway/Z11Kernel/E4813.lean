import Conway.Z11Kernel
import Conway.Z11Kernel.L4814
import Conway.Z11Kernel.L4815
import Conway.Z11Kernel.L4816
import Conway.Z11Kernel.E4817

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4813 : rowOpen [2015584, 3843074] 7 19874 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4813_0 : step 0 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = some (8, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4813_1 : step 1 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = some (8, 299810, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_4813_2 : step 2 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = some (8, 579746, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_4813_3 : step 3 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = some (8, 859682, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4813_4 : step 4 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4813_5 : step 5 [2015584, 3843074] 7 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4813 : search 176 [2015584, 3843074] 7 19874 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3843074] 8 19874 5 13 5 9 [5, 7] ++ search 175 [2015584, 3843074] 8 299810 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3843074] 8 579746 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3843074] 8 859682 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4813]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4813_0, step_4813_1, step_4813_2, step_4813_3, step_4813_4, step_4813_5]

theorem empty_4813 : search 176 [2015584, 3843074] 7 19874 5 13 5 9 [5, 7] = [] := by
  rw [shape_4813]
  rw [leaf_4814, leaf_4815, leaf_4816, empty_4817]
  rfl
