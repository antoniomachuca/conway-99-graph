import Conway.Z11Kernel
import Conway.Z11Kernel.L2754
import Conway.Z11Kernel.L2755
import Conway.Z11Kernel.E2756

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2753 : rowOpen [2015584, 4589354] 8 113402 2 4 [2, 4] = true := by
  decide +kernel

theorem step_2753_0 : step 0 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = some (9, 113402, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_2753_1 : step 1 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = some (9, 1793018, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_2753_2 : step 2 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = some (9, 3472634, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_2753_3 : step 3 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2753_4 : step 4 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2753_5 : step 5 [2015584, 4589354] 8 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_2753 : search 175 [2015584, 4589354] 8 113402 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4589354] 9 113402 2 4 5 9 [2, 4] ++ search 174 [2015584, 4589354] 9 1793018 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4589354] 9 3472634 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2753]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2753_0, step_2753_1, step_2753_2, step_2753_3, step_2753_4, step_2753_5]

theorem empty_2753 : search 175 [2015584, 4589354] 8 113402 2 4 5 9 [2, 4] = [] := by
  rw [shape_2753]
  rw [leaf_2754, leaf_2755, empty_2756]
  rfl
