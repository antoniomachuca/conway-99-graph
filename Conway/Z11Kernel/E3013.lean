import Conway.Z11Kernel
import Conway.Z11Kernel.L3014
import Conway.Z11Kernel.L3015
import Conway.Z11Kernel.E3016
import Conway.Z11Kernel.L3032

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3013 : rowOpen [2015584, 4045034] 6 4538 6 12 [6, 12] = true := by
  decide +kernel

theorem step_3013_0 : step 0 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = some (7, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_3013_1 : step 1 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = some (7, 51194, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_3013_2 : step 2 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = some (7, 97850, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3013_3 : step 3 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = some (7, 144506, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_3013_4 : step 4 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_3013_5 : step 5 [2015584, 4045034] 6 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_3013 : search 177 [2015584, 4045034] 6 4538 6 12 5 9 [6, 12] =
    (((((search 176 [2015584, 4045034] 7 4538 6 12 5 9 [6, 12] ++ search 176 [2015584, 4045034] 7 51194 5 11 5 9 [5, 10]) ++ search 176 [2015584, 4045034] 7 97850 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4045034] 7 144506 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3013]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3013_0, step_3013_1, step_3013_2, step_3013_3, step_3013_4, step_3013_5]

theorem empty_3013 : search 177 [2015584, 4045034] 6 4538 6 12 5 9 [6, 12] = [] := by
  rw [shape_3013]
  rw [leaf_3014, leaf_3015, empty_3016, leaf_3032]
  rfl
