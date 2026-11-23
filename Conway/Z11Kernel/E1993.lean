import Conway.Z11Kernel
import Conway.Z11Kernel.L1994
import Conway.Z11Kernel.L1995
import Conway.Z11Kernel.L1996
import Conway.Z11Kernel.L1997

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1993 : rowOpen [57584] 7 15819 5 13 [0] = true := by
  decide +kernel

theorem step_1993_0 : step 0 [57584] 7 15819 5 13 5 [0] = some (8, 15819, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1993_1 : step 1 [57584] 7 15819 5 13 5 [0] = some (8, 295755, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1993_2 : step 2 [57584] 7 15819 5 13 5 [0] = some (8, 575691, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1993_3 : step 3 [57584] 7 15819 5 13 5 [0] = some (8, 855627, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1993_4 : step 4 [57584] 7 15819 5 13 5 [0] = none := by
  decide +kernel

theorem step_1993_5 : step 5 [57584] 7 15819 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1993 : search 184 [57584] 7 15819 5 13 5 9 [0] =
    (((((search 183 [57584] 8 15819 5 13 5 9 [0] ++ search 183 [57584] 8 295755 4 12 5 9 [0]) ++ search 183 [57584] 8 575691 3 9 5 9 [0]) ++ search 183 [57584] 8 855627 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1993]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1993_0, step_1993_1, step_1993_2, step_1993_3, step_1993_4, step_1993_5]

theorem empty_1993 : search 184 [57584] 7 15819 5 13 5 9 [0] = [] := by
  rw [shape_1993]
  rw [leaf_1994, leaf_1995, leaf_1996, leaf_1997]
  rfl
