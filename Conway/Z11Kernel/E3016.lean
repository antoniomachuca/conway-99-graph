import Conway.Z11Kernel
import Conway.Z11Kernel.L3017
import Conway.Z11Kernel.L3018
import Conway.Z11Kernel.E3019

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3016 : rowOpen [2015584, 4045034] 7 97850 4 8 [4, 8] = true := by
  decide +kernel

theorem step_3016_0 : step 0 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = some (8, 97850, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3016_1 : step 1 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = some (8, 377786, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_3016_2 : step 2 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = some (8, 657722, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3016_3 : step 3 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3016_4 : step 4 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3016_5 : step 5 [2015584, 4045034] 7 97850 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_3016 : search 176 [2015584, 4045034] 7 97850 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4045034] 8 97850 4 8 5 9 [4, 8] ++ search 175 [2015584, 4045034] 8 377786 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4045034] 8 657722 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3016]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3016_0, step_3016_1, step_3016_2, step_3016_3, step_3016_4, step_3016_5]

theorem empty_3016 : search 176 [2015584, 4045034] 7 97850 4 8 5 9 [4, 8] = [] := by
  rw [shape_3016]
  rw [leaf_3017, leaf_3018, empty_3019]
  rfl
