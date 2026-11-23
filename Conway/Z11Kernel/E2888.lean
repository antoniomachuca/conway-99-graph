import Conway.Z11Kernel
import Conway.Z11Kernel.L2889
import Conway.Z11Kernel.L2890
import Conway.Z11Kernel.L2891
import Conway.Z11Kernel.E2892

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2888 : rowOpen [2015584] 8 444746 3 9 [3] = true := by
  decide +kernel

theorem step_2888_0 : step 0 [2015584] 8 444746 3 9 5 [3] = some (9, 444746, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2888_1 : step 1 [2015584] 8 444746 3 9 5 [3] = some (9, 2124362, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_2888_2 : step 2 [2015584] 8 444746 3 9 5 [3] = some (9, 3803978, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_2888_3 : step 3 [2015584] 8 444746 3 9 5 [3] = some (9, 5483594, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2888_4 : step 4 [2015584] 8 444746 3 9 5 [3] = none := by
  decide +kernel

theorem step_2888_5 : step 5 [2015584] 8 444746 3 9 5 [3] = none := by
  decide +kernel

theorem shape_2888 : search 183 [2015584] 8 444746 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 444746 3 9 5 9 [3] ++ search 182 [2015584] 9 2124362 2 8 5 9 [2]) ++ search 182 [2015584] 9 3803978 1 5 5 9 [1]) ++ search 182 [2015584] 9 5483594 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2888]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2888_0, step_2888_1, step_2888_2, step_2888_3, step_2888_4, step_2888_5]

theorem empty_2888 : search 183 [2015584] 8 444746 3 9 5 9 [3] = [] := by
  rw [shape_2888]
  rw [leaf_2889, leaf_2890, leaf_2891, empty_2892]
  rfl
