import Conway.Z11Kernel
import Conway.Z11Kernel.L5820
import Conway.Z11Kernel.L5821
import Conway.Z11Kernel.L5822
import Conway.Z11Kernel.E5823

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5819 : rowOpen [2015584] 8 119666 3 9 [3] = true := by
  decide +kernel

theorem step_5819_0 : step 0 [2015584] 8 119666 3 9 5 [3] = some (9, 119666, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5819_1 : step 1 [2015584] 8 119666 3 9 5 [3] = some (9, 1799282, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5819_2 : step 2 [2015584] 8 119666 3 9 5 [3] = some (9, 3478898, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_5819_3 : step 3 [2015584] 8 119666 3 9 5 [3] = some (9, 5158514, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5819_4 : step 4 [2015584] 8 119666 3 9 5 [3] = none := by
  decide +kernel

theorem step_5819_5 : step 5 [2015584] 8 119666 3 9 5 [3] = none := by
  decide +kernel

theorem shape_5819 : search 183 [2015584] 8 119666 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 119666 3 9 5 9 [3] ++ search 182 [2015584] 9 1799282 2 8 5 9 [2]) ++ search 182 [2015584] 9 3478898 1 5 5 9 [1]) ++ search 182 [2015584] 9 5158514 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5819]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5819_0, step_5819_1, step_5819_2, step_5819_3, step_5819_4, step_5819_5]

theorem empty_5819 : search 183 [2015584] 8 119666 3 9 5 9 [3] = [] := by
  rw [shape_5819]
  rw [leaf_5820, leaf_5821, leaf_5822, empty_5823]
  rfl
