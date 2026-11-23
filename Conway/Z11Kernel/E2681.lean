import Conway.Z11Kernel
import Conway.Z11Kernel.L2682
import Conway.Z11Kernel.L2683
import Conway.Z11Kernel.L2684
import Conway.Z11Kernel.L2685

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2681 : rowOpen [2015584, 6027914, 2034074] 4 547 7 17 [7, 17, 11] = true := by
  decide +kernel

theorem step_2681_0 : step 0 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = some (5, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_2681_1 : step 1 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = some (5, 1843, 6, 16, 5, [6, 16, 8]) := by
  decide +kernel

theorem step_2681_2 : step 2 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = some (5, 3139, 5, 13, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_2681_3 : step 3 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = some (5, 4435, 4, 8, 5, [4, 14, 2]) := by
  decide +kernel

theorem step_2681_4 : step 4 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = none := by
  decide +kernel

theorem step_2681_5 : step 5 [2015584, 6027914, 2034074] 4 547 7 17 5 [7, 17, 11] = none := by
  decide +kernel

theorem shape_2681 : search 172 [2015584, 6027914, 2034074] 4 547 7 17 5 9 [7, 17, 11] =
    (((((search 171 [2015584, 6027914, 2034074] 5 547 7 17 5 9 [7, 17, 11] ++ search 171 [2015584, 6027914, 2034074] 5 1843 6 16 5 9 [6, 16, 8]) ++ search 171 [2015584, 6027914, 2034074] 5 3139 5 13 5 9 [5, 15, 5]) ++ search 171 [2015584, 6027914, 2034074] 5 4435 4 8 5 9 [4, 14, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2681]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2681_0, step_2681_1, step_2681_2, step_2681_3, step_2681_4, step_2681_5]

theorem empty_2681 : search 172 [2015584, 6027914, 2034074] 4 547 7 17 5 9 [7, 17, 11] = [] := by
  rw [shape_2681]
  rw [leaf_2682, leaf_2683, leaf_2684, leaf_2685]
  rfl
