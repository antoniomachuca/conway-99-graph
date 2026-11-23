import Conway.Z11Kernel
import Conway.Z11Kernel.L1682
import Conway.Z11Kernel.E1683

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1681 : rowOpen [57584] 7 203727 2 2 [0] = true := by
  decide +kernel

theorem step_1681_0 : step 0 [57584] 7 203727 2 2 5 [0] = some (8, 203727, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1681_1 : step 1 [57584] 7 203727 2 2 5 [0] = some (8, 483663, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1681_2 : step 2 [57584] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_1681_3 : step 3 [57584] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_1681_4 : step 4 [57584] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_1681_5 : step 5 [57584] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem shape_1681 : search 184 [57584] 7 203727 2 2 5 9 [0] =
    (((((search 183 [57584] 8 203727 2 2 5 9 [0] ++ search 183 [57584] 8 483663 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1681]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1681_0, step_1681_1, step_1681_2, step_1681_3, step_1681_4, step_1681_5]

theorem empty_1681 : search 184 [57584] 7 203727 2 2 5 9 [0] = [] := by
  rw [shape_1681]
  rw [leaf_1682, empty_1683]
  rfl
