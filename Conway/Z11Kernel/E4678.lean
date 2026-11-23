import Conway.Z11Kernel
import Conway.Z11Kernel.E4679
import Conway.Z11Kernel.L4693

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4678 : rowOpen [2015584, 4542914] 7 159842 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4678_0 : step 0 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = some (8, 159842, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4678_1 : step 1 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = some (8, 439778, 1, 3, 5, [1, 0]) := by
  decide +kernel

theorem step_4678_2 : step 2 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4678_3 : step 3 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4678_4 : step 4 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4678_5 : step 5 [2015584, 4542914] 7 159842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4678 : search 176 [2015584, 4542914] 7 159842 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 4542914] 8 159842 2 4 5 9 [2, 4] ++ search 175 [2015584, 4542914] 8 439778 1 3 5 9 [1, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4678]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4678_0, step_4678_1, step_4678_2, step_4678_3, step_4678_4, step_4678_5]

theorem empty_4678 : search 176 [2015584, 4542914] 7 159842 2 4 5 9 [2, 4] = [] := by
  rw [shape_4678]
  rw [empty_4679, leaf_4693]
  rfl
