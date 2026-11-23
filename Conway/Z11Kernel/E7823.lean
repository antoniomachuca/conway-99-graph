import Conway.Z11Kernel
import Conway.Z11Kernel.L7824
import Conway.Z11Kernel.E7825

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7823 : rowOpen [2015584, 5150954] 8 1231418 1 1 [1, 3] = true := by
  decide +kernel

theorem step_7823_0 : step 0 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = some (9, 1231418, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7823_1 : step 1 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = some (9, 2911034, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7823_2 : step 2 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7823_3 : step 3 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7823_4 : step 4 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7823_5 : step 5 [2015584, 5150954] 8 1231418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_7823 : search 175 [2015584, 5150954] 8 1231418 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5150954] 9 1231418 1 1 5 9 [1, 3] ++ search 174 [2015584, 5150954] 9 2911034 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7823]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7823_0, step_7823_1, step_7823_2, step_7823_3, step_7823_4, step_7823_5]

theorem empty_7823 : search 175 [2015584, 5150954] 8 1231418 1 1 5 9 [1, 3] = [] := by
  rw [shape_7823]
  rw [leaf_7824, empty_7825]
  rfl
