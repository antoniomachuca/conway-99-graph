import Conway.Z11Kernel
import Conway.Z11Kernel.E3013
import Conway.Z11Kernel.L3033
import Conway.Z11Kernel.L3034
import Conway.Z11Kernel.L3035

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3012 : rowOpen [2015584, 4045034] 5 4538 6 12 [6, 12] = true := by
  decide +kernel

theorem step_3012_0 : step 0 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = some (6, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_3012_1 : step 1 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = some (6, 12314, 5, 11, 5, [5, 8]) := by
  decide +kernel

theorem step_3012_2 : step 2 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = some (6, 20090, 4, 8, 5, [4, 4]) := by
  decide +kernel

theorem step_3012_3 : step 3 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = some (6, 27866, 3, 3, 5, [3, 0]) := by
  decide +kernel

theorem step_3012_4 : step 4 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_3012_5 : step 5 [2015584, 4045034] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_3012 : search 178 [2015584, 4045034] 5 4538 6 12 5 9 [6, 12] =
    (((((search 177 [2015584, 4045034] 6 4538 6 12 5 9 [6, 12] ++ search 177 [2015584, 4045034] 6 12314 5 11 5 9 [5, 8]) ++ search 177 [2015584, 4045034] 6 20090 4 8 5 9 [4, 4]) ++ search 177 [2015584, 4045034] 6 27866 3 3 5 9 [3, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3012]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3012_0, step_3012_1, step_3012_2, step_3012_3, step_3012_4, step_3012_5]

theorem empty_3012 : search 178 [2015584, 4045034] 5 4538 6 12 5 9 [6, 12] = [] := by
  rw [shape_3012]
  rw [empty_3013, leaf_3033, leaf_3034, leaf_3035]
  rfl
