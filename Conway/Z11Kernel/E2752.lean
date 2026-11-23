import Conway.Z11Kernel
import Conway.Z11Kernel.E2753
import Conway.Z11Kernel.L2766

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2752 : rowOpen [2015584, 4589354] 7 113402 2 4 [2, 4] = true := by
  decide +kernel

theorem step_2752_0 : step 0 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = some (8, 113402, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_2752_1 : step 1 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = some (8, 393338, 1, 3, 5, [1, 0]) := by
  decide +kernel

theorem step_2752_2 : step 2 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2752_3 : step 3 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2752_4 : step 4 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2752_5 : step 5 [2015584, 4589354] 7 113402 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_2752 : search 176 [2015584, 4589354] 7 113402 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 4589354] 8 113402 2 4 5 9 [2, 4] ++ search 175 [2015584, 4589354] 8 393338 1 3 5 9 [1, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2752]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2752_0, step_2752_1, step_2752_2, step_2752_3, step_2752_4, step_2752_5]

theorem empty_2752 : search 176 [2015584, 4589354] 7 113402 2 4 5 9 [2, 4] = [] := by
  rw [shape_2752]
  rw [empty_2753, leaf_2766]
  rfl
