import Conway.Z11Kernel
import Conway.Z11Kernel.L1694
import Conway.Z11Kernel.L1695
import Conway.Z11Kernel.L1696
import Conway.Z11Kernel.E1697

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1693 : rowOpen [57584] 6 10623 6 18 [3] = true := by
  decide +kernel

theorem step_1693_0 : step 0 [57584] 6 10623 6 18 5 [3] = some (7, 10623, 6, 18, 5, [3]) := by
  decide +kernel

theorem step_1693_1 : step 1 [57584] 6 10623 6 18 5 [3] = some (7, 57279, 5, 17, 5, [2]) := by
  decide +kernel

theorem step_1693_2 : step 2 [57584] 6 10623 6 18 5 [3] = some (7, 103935, 4, 14, 5, [1]) := by
  decide +kernel

theorem step_1693_3 : step 3 [57584] 6 10623 6 18 5 [3] = some (7, 150591, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1693_4 : step 4 [57584] 6 10623 6 18 5 [3] = none := by
  decide +kernel

theorem step_1693_5 : step 5 [57584] 6 10623 6 18 5 [3] = none := by
  decide +kernel

theorem shape_1693 : search 185 [57584] 6 10623 6 18 5 9 [3] =
    (((((search 184 [57584] 7 10623 6 18 5 9 [3] ++ search 184 [57584] 7 57279 5 17 5 9 [2]) ++ search 184 [57584] 7 103935 4 14 5 9 [1]) ++ search 184 [57584] 7 150591 3 9 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1693]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1693_0, step_1693_1, step_1693_2, step_1693_3, step_1693_4, step_1693_5]

theorem empty_1693 : search 185 [57584] 6 10623 6 18 5 9 [3] = [] := by
  rw [shape_1693]
  rw [leaf_1694, leaf_1695, leaf_1696, empty_1697]
  rfl
