import Conway.Z11Kernel
import Conway.Z11Kernel.E4813
import Conway.Z11Kernel.L4831

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4812 : rowOpen [2015584, 3843074] 6 19874 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4812_0 : step 0 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = some (7, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4812_1 : step 1 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = some (7, 66530, 4, 12, 5, [4, 3]) := by
  decide +kernel

theorem step_4812_2 : step 2 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4812_3 : step 3 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4812_4 : step 4 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4812_5 : step 5 [2015584, 3843074] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4812 : search 177 [2015584, 3843074] 6 19874 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 3843074] 7 19874 5 13 5 9 [5, 7] ++ search 176 [2015584, 3843074] 7 66530 4 12 5 9 [4, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4812]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4812_0, step_4812_1, step_4812_2, step_4812_3, step_4812_4, step_4812_5]

theorem empty_4812 : search 177 [2015584, 3843074] 6 19874 5 13 5 9 [5, 7] = [] := by
  rw [shape_4812]
  rw [empty_4813, leaf_4831]
  rfl
