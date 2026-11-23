import Conway.Z11Kernel
import Conway.Z11Kernel.L2552
import Conway.Z11Kernel.L2553
import Conway.Z11Kernel.L2554
import Conway.Z11Kernel.E2555

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2551 : rowOpen [2015584] 8 672626 3 9 [3] = true := by
  decide +kernel

theorem step_2551_0 : step 0 [2015584] 8 672626 3 9 5 [3] = some (9, 672626, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2551_1 : step 1 [2015584] 8 672626 3 9 5 [3] = some (9, 2352242, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_2551_2 : step 2 [2015584] 8 672626 3 9 5 [3] = some (9, 4031858, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_2551_3 : step 3 [2015584] 8 672626 3 9 5 [3] = some (9, 5711474, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2551_4 : step 4 [2015584] 8 672626 3 9 5 [3] = none := by
  decide +kernel

theorem step_2551_5 : step 5 [2015584] 8 672626 3 9 5 [3] = none := by
  decide +kernel

theorem shape_2551 : search 183 [2015584] 8 672626 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 672626 3 9 5 9 [3] ++ search 182 [2015584] 9 2352242 2 8 5 9 [2]) ++ search 182 [2015584] 9 4031858 1 5 5 9 [1]) ++ search 182 [2015584] 9 5711474 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2551]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2551_0, step_2551_1, step_2551_2, step_2551_3, step_2551_4, step_2551_5]

theorem empty_2551 : search 183 [2015584] 8 672626 3 9 5 9 [3] = [] := by
  rw [shape_2551]
  rw [leaf_2552, leaf_2553, leaf_2554, empty_2555]
  rfl
