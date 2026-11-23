import Conway.Z11Kernel
import Conway.Z11Kernel.L1767
import Conway.Z11Kernel.E1768
import Conway.Z11Kernel.L1776
import Conway.Z11Kernel.L1777

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1766 : rowOpen [57584] 7 95295 4 10 [0] = true := by
  decide +kernel

theorem step_1766_0 : step 0 [57584] 7 95295 4 10 5 [0] = some (8, 95295, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1766_1 : step 1 [57584] 7 95295 4 10 5 [0] = some (8, 375231, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1766_2 : step 2 [57584] 7 95295 4 10 5 [0] = some (8, 655167, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1766_3 : step 3 [57584] 7 95295 4 10 5 [0] = some (8, 935103, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1766_4 : step 4 [57584] 7 95295 4 10 5 [0] = none := by
  decide +kernel

theorem step_1766_5 : step 5 [57584] 7 95295 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1766 : search 184 [57584] 7 95295 4 10 5 9 [0] =
    (((((search 183 [57584] 8 95295 4 10 5 9 [0] ++ search 183 [57584] 8 375231 3 9 5 9 [0]) ++ search 183 [57584] 8 655167 2 6 5 9 [0]) ++ search 183 [57584] 8 935103 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1766]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1766_0, step_1766_1, step_1766_2, step_1766_3, step_1766_4, step_1766_5]

theorem empty_1766 : search 184 [57584] 7 95295 4 10 5 9 [0] = [] := by
  rw [shape_1766]
  rw [leaf_1767, empty_1768, leaf_1776, leaf_1777]
  rfl
