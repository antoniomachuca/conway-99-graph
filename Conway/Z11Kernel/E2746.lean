import Conway.Z11Kernel
import Conway.Z11Kernel.L2747
import Conway.Z11Kernel.L2748
import Conway.Z11Kernel.E2749
import Conway.Z11Kernel.L2767

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2746 : rowOpen [2015584, 4589354] 5 4538 6 12 [6, 12] = true := by
  decide +kernel

theorem step_2746_0 : step 0 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = some (6, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2746_1 : step 1 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = some (6, 12314, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_2746_2 : step 2 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = some (6, 20090, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_2746_3 : step 3 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = some (6, 27866, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_2746_4 : step 4 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_2746_5 : step 5 [2015584, 4589354] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_2746 : search 178 [2015584, 4589354] 5 4538 6 12 5 9 [6, 12] =
    (((((search 177 [2015584, 4589354] 6 4538 6 12 5 9 [6, 12] ++ search 177 [2015584, 4589354] 6 12314 5 11 5 9 [5, 10]) ++ search 177 [2015584, 4589354] 6 20090 4 8 5 9 [4, 8]) ++ search 177 [2015584, 4589354] 6 27866 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2746]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2746_0, step_2746_1, step_2746_2, step_2746_3, step_2746_4, step_2746_5]

theorem empty_2746 : search 178 [2015584, 4589354] 5 4538 6 12 5 9 [6, 12] = [] := by
  rw [shape_2746]
  rw [leaf_2747, leaf_2748, empty_2749, leaf_2767]
  rfl
