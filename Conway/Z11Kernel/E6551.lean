import Conway.Z11Kernel
import Conway.Z11Kernel.L6552
import Conway.Z11Kernel.L6553
import Conway.Z11Kernel.E6554

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6551 : rowOpen [2015584] 8 587522 2 4 [2] = true := by
  decide +kernel

theorem step_6551_0 : step 0 [2015584] 8 587522 2 4 5 [2] = some (9, 587522, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6551_1 : step 1 [2015584] 8 587522 2 4 5 [2] = some (9, 2267138, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6551_2 : step 2 [2015584] 8 587522 2 4 5 [2] = some (9, 3946754, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6551_3 : step 3 [2015584] 8 587522 2 4 5 [2] = none := by
  decide +kernel

theorem step_6551_4 : step 4 [2015584] 8 587522 2 4 5 [2] = none := by
  decide +kernel

theorem step_6551_5 : step 5 [2015584] 8 587522 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6551 : search 183 [2015584] 8 587522 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 587522 2 4 5 9 [2] ++ search 182 [2015584] 9 2267138 1 3 5 9 [1]) ++ search 182 [2015584] 9 3946754 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6551]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6551_0, step_6551_1, step_6551_2, step_6551_3, step_6551_4, step_6551_5]

theorem empty_6551 : search 183 [2015584] 8 587522 2 4 5 9 [2] = [] := by
  rw [shape_6551]
  rw [leaf_6552, leaf_6553, empty_6554]
  rfl
