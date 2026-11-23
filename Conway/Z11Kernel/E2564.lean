import Conway.Z11Kernel
import Conway.Z11Kernel.L2565
import Conway.Z11Kernel.L2566
import Conway.Z11Kernel.L2567
import Conway.Z11Kernel.L2568
import Conway.Z11Kernel.L2569

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2564 : rowOpen [2015584, 5711474] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2564_0 : step 0 [2015584, 5711474] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2564_1 : step 1 [2015584, 5711474] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 18]) := by
  decide +kernel

theorem step_2564_2 : step 2 [2015584, 5711474] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 18]) := by
  decide +kernel

theorem step_2564_3 : step 3 [2015584, 5711474] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 18]) := by
  decide +kernel

theorem step_2564_4 : step 4 [2015584, 5711474] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 18]) := by
  decide +kernel

theorem step_2564_5 : step 5 [2015584, 5711474] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2564 : search 180 [2015584, 5711474] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 5711474] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 5711474] 4 290 9 23 5 9 [7, 18]) ++ search 179 [2015584, 5711474] 4 506 8 20 5 9 [6, 18]) ++ search 179 [2015584, 5711474] 4 722 7 15 5 9 [5, 18]) ++ search 179 [2015584, 5711474] 4 938 6 8 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2564]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2564_0, step_2564_1, step_2564_2, step_2564_3, step_2564_4, step_2564_5]

theorem empty_2564 : search 180 [2015584, 5711474] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2564]
  rw [leaf_2565, leaf_2566, leaf_2567, leaf_2568, leaf_2569]
  rfl
