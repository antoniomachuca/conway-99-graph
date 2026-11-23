import Conway.Z11Kernel
import Conway.Z11Kernel.L2743
import Conway.Z11Kernel.L2744
import Conway.Z11Kernel.L2745
import Conway.Z11Kernel.E2746
import Conway.Z11Kernel.L2768

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2742 : rowOpen [2015584, 4589354] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_2742_0 : step 0 [2015584, 4589354] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2742_1 : step 1 [2015584, 4589354] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 14]) := by
  decide +kernel

theorem step_2742_2 : step 2 [2015584, 4589354] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 13]) := by
  decide +kernel

theorem step_2742_3 : step 3 [2015584, 4589354] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2742_4 : step 4 [2015584, 4589354] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 11]) := by
  decide +kernel

theorem step_2742_5 : step 5 [2015584, 4589354] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_2742 : search 179 [2015584, 4589354] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 4589354] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 4589354] 5 1946 8 20 5 9 [8, 14]) ++ search 178 [2015584, 4589354] 5 3242 7 17 5 9 [7, 13]) ++ search 178 [2015584, 4589354] 5 4538 6 12 5 9 [6, 12]) ++ search 178 [2015584, 4589354] 5 5834 5 5 5 9 [5, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2742]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2742_0, step_2742_1, step_2742_2, step_2742_3, step_2742_4, step_2742_5]

theorem empty_2742 : search 179 [2015584, 4589354] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_2742]
  rw [leaf_2743, leaf_2744, leaf_2745, empty_2746, leaf_2768]
  rfl
