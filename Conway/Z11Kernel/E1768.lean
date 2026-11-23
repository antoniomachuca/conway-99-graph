import Conway.Z11Kernel
import Conway.Z11Kernel.L1769
import Conway.Z11Kernel.L1770
import Conway.Z11Kernel.L1771
import Conway.Z11Kernel.E1772

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1768 : rowOpen [57584] 8 375231 3 9 [0] = true := by
  decide +kernel

theorem step_1768_0 : step 0 [57584] 8 375231 3 9 5 [0] = some (9, 375231, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1768_1 : step 1 [57584] 8 375231 3 9 5 [0] = some (9, 2054847, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_1768_2 : step 2 [57584] 8 375231 3 9 5 [0] = some (9, 3734463, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_1768_3 : step 3 [57584] 8 375231 3 9 5 [0] = some (9, 5414079, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1768_4 : step 4 [57584] 8 375231 3 9 5 [0] = none := by
  decide +kernel

theorem step_1768_5 : step 5 [57584] 8 375231 3 9 5 [0] = none := by
  decide +kernel

theorem shape_1768 : search 183 [57584] 8 375231 3 9 5 9 [0] =
    (((((search 182 [57584] 9 375231 3 9 5 9 [0] ++ search 182 [57584] 9 2054847 2 8 5 9 [0]) ++ search 182 [57584] 9 3734463 1 5 5 9 [0]) ++ search 182 [57584] 9 5414079 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1768]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1768_0, step_1768_1, step_1768_2, step_1768_3, step_1768_4, step_1768_5]

theorem empty_1768 : search 183 [57584] 8 375231 3 9 5 9 [0] = [] := by
  rw [shape_1768]
  rw [leaf_1769, leaf_1770, leaf_1771, empty_1772]
  rfl
