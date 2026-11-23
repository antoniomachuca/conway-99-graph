import Conway.Z11Kernel
import Conway.Z11Kernel.L1638
import Conway.Z11Kernel.E1639
import Conway.Z11Kernel.L1644
import Conway.Z11Kernel.L1645

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1637 : rowOpen [57584] 4 651 8 16 [7] = true := by
  decide +kernel

theorem step_1637_0 : step 0 [57584] 4 651 8 16 5 [7] = some (5, 651, 8, 16, 5, [7]) := by
  decide +kernel

theorem step_1637_1 : step 1 [57584] 4 651 8 16 5 [7] = some (5, 1947, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_1637_2 : step 2 [57584] 4 651 8 16 5 [7] = some (5, 3243, 6, 12, 5, [3]) := by
  decide +kernel

theorem step_1637_3 : step 3 [57584] 4 651 8 16 5 [7] = some (5, 4539, 5, 7, 5, [1]) := by
  decide +kernel

theorem step_1637_4 : step 4 [57584] 4 651 8 16 5 [7] = none := by
  decide +kernel

theorem step_1637_5 : step 5 [57584] 4 651 8 16 5 [7] = none := by
  decide +kernel

theorem shape_1637 : search 187 [57584] 4 651 8 16 5 9 [7] =
    (((((search 186 [57584] 5 651 8 16 5 9 [7] ++ search 186 [57584] 5 1947 7 15 5 9 [5]) ++ search 186 [57584] 5 3243 6 12 5 9 [3]) ++ search 186 [57584] 5 4539 5 7 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1637]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1637_0, step_1637_1, step_1637_2, step_1637_3, step_1637_4, step_1637_5]

theorem empty_1637 : search 187 [57584] 4 651 8 16 5 9 [7] = [] := by
  rw [shape_1637]
  rw [leaf_1638, empty_1639, leaf_1644, leaf_1645]
  rfl
