import Conway.Z11Kernel
import Conway.Z11Kernel.L1729
import Conway.Z11Kernel.E1730
import Conway.Z11Kernel.L1738
import Conway.Z11Kernel.E1739

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1728 : rowOpen [57584] 7 19695 4 10 [0] = true := by
  decide +kernel

theorem step_1728_0 : step 0 [57584] 7 19695 4 10 5 [0] = some (8, 19695, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1728_1 : step 1 [57584] 7 19695 4 10 5 [0] = some (8, 299631, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1728_2 : step 2 [57584] 7 19695 4 10 5 [0] = some (8, 579567, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1728_3 : step 3 [57584] 7 19695 4 10 5 [0] = some (8, 859503, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1728_4 : step 4 [57584] 7 19695 4 10 5 [0] = none := by
  decide +kernel

theorem step_1728_5 : step 5 [57584] 7 19695 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1728 : search 184 [57584] 7 19695 4 10 5 9 [0] =
    (((((search 183 [57584] 8 19695 4 10 5 9 [0] ++ search 183 [57584] 8 299631 3 9 5 9 [0]) ++ search 183 [57584] 8 579567 2 6 5 9 [0]) ++ search 183 [57584] 8 859503 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1728]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1728_0, step_1728_1, step_1728_2, step_1728_3, step_1728_4, step_1728_5]

theorem empty_1728 : search 184 [57584] 7 19695 4 10 5 9 [0] = [] := by
  rw [shape_1728]
  rw [leaf_1729, empty_1730, leaf_1738, empty_1739]
  rfl
