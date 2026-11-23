import Conway.Z11Kernel
import Conway.Z11Kernel.L1865
import Conway.Z11Kernel.L1866
import Conway.Z11Kernel.L1867
import Conway.Z11Kernel.E1868

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1864 : rowOpen [57584] 6 1527 7 17 [3] = true := by
  decide +kernel

theorem step_1864_0 : step 0 [57584] 6 1527 7 17 5 [3] = some (7, 1527, 7, 17, 5, [3]) := by
  decide +kernel

theorem step_1864_1 : step 1 [57584] 6 1527 7 17 5 [3] = some (7, 48183, 6, 16, 5, [2]) := by
  decide +kernel

theorem step_1864_2 : step 2 [57584] 6 1527 7 17 5 [3] = some (7, 94839, 5, 13, 5, [1]) := by
  decide +kernel

theorem step_1864_3 : step 3 [57584] 6 1527 7 17 5 [3] = some (7, 141495, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_1864_4 : step 4 [57584] 6 1527 7 17 5 [3] = none := by
  decide +kernel

theorem step_1864_5 : step 5 [57584] 6 1527 7 17 5 [3] = none := by
  decide +kernel

theorem shape_1864 : search 185 [57584] 6 1527 7 17 5 9 [3] =
    (((((search 184 [57584] 7 1527 7 17 5 9 [3] ++ search 184 [57584] 7 48183 6 16 5 9 [2]) ++ search 184 [57584] 7 94839 5 13 5 9 [1]) ++ search 184 [57584] 7 141495 4 8 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1864]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1864_0, step_1864_1, step_1864_2, step_1864_3, step_1864_4, step_1864_5]

theorem empty_1864 : search 185 [57584] 6 1527 7 17 5 9 [3] = [] := by
  rw [shape_1864]
  rw [leaf_1865, leaf_1866, leaf_1867, empty_1868]
  rfl
