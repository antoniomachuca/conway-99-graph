import Conway.Z11Kernel
import Conway.Z11Kernel.L1640
import Conway.Z11Kernel.L1641
import Conway.Z11Kernel.L1642
import Conway.Z11Kernel.L1643

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1639 : rowOpen [57584] 5 1947 7 15 [5] = true := by
  decide +kernel

theorem step_1639_0 : step 0 [57584] 5 1947 7 15 5 [5] = some (6, 1947, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_1639_1 : step 1 [57584] 5 1947 7 15 5 [5] = some (6, 9723, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_1639_2 : step 2 [57584] 5 1947 7 15 5 [5] = some (6, 17499, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_1639_3 : step 3 [57584] 5 1947 7 15 5 [5] = some (6, 25275, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1639_4 : step 4 [57584] 5 1947 7 15 5 [5] = none := by
  decide +kernel

theorem step_1639_5 : step 5 [57584] 5 1947 7 15 5 [5] = none := by
  decide +kernel

theorem shape_1639 : search 186 [57584] 5 1947 7 15 5 9 [5] =
    (((((search 185 [57584] 6 1947 7 15 5 9 [5] ++ search 185 [57584] 6 9723 6 14 5 9 [4]) ++ search 185 [57584] 6 17499 5 11 5 9 [3]) ++ search 185 [57584] 6 25275 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1639]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1639_0, step_1639_1, step_1639_2, step_1639_3, step_1639_4, step_1639_5]

theorem empty_1639 : search 186 [57584] 5 1947 7 15 5 9 [5] = [] := by
  rw [shape_1639]
  rw [leaf_1640, leaf_1641, leaf_1642, leaf_1643]
  rfl
