import Conway.Z11Kernel
import Conway.Z11Kernel.L1740
import Conway.Z11Kernel.E1741

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1739 : rowOpen [57584] 8 859503 1 1 [0] = true := by
  decide +kernel

theorem step_1739_0 : step 0 [57584] 8 859503 1 1 5 [0] = some (9, 859503, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1739_1 : step 1 [57584] 8 859503 1 1 5 [0] = some (9, 2539119, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1739_2 : step 2 [57584] 8 859503 1 1 5 [0] = none := by
  decide +kernel

theorem step_1739_3 : step 3 [57584] 8 859503 1 1 5 [0] = none := by
  decide +kernel

theorem step_1739_4 : step 4 [57584] 8 859503 1 1 5 [0] = none := by
  decide +kernel

theorem step_1739_5 : step 5 [57584] 8 859503 1 1 5 [0] = none := by
  decide +kernel

theorem shape_1739 : search 183 [57584] 8 859503 1 1 5 9 [0] =
    (((((search 182 [57584] 9 859503 1 1 5 9 [0] ++ search 182 [57584] 9 2539119 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1739]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1739_0, step_1739_1, step_1739_2, step_1739_3, step_1739_4, step_1739_5]

theorem empty_1739 : search 183 [57584] 8 859503 1 1 5 9 [0] = [] := by
  rw [shape_1739]
  rw [leaf_1740, empty_1741]
  rfl
