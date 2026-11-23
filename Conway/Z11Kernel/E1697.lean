import Conway.Z11Kernel
import Conway.Z11Kernel.L1698
import Conway.Z11Kernel.L1699
import Conway.Z11Kernel.L1700
import Conway.Z11Kernel.L1701

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1697 : rowOpen [57584] 7 150591 3 9 [0] = true := by
  decide +kernel

theorem step_1697_0 : step 0 [57584] 7 150591 3 9 5 [0] = some (8, 150591, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1697_1 : step 1 [57584] 7 150591 3 9 5 [0] = some (8, 430527, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_1697_2 : step 2 [57584] 7 150591 3 9 5 [0] = some (8, 710463, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_1697_3 : step 3 [57584] 7 150591 3 9 5 [0] = some (8, 990399, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1697_4 : step 4 [57584] 7 150591 3 9 5 [0] = none := by
  decide +kernel

theorem step_1697_5 : step 5 [57584] 7 150591 3 9 5 [0] = none := by
  decide +kernel

theorem shape_1697 : search 184 [57584] 7 150591 3 9 5 9 [0] =
    (((((search 183 [57584] 8 150591 3 9 5 9 [0] ++ search 183 [57584] 8 430527 2 8 5 9 [0]) ++ search 183 [57584] 8 710463 1 5 5 9 [0]) ++ search 183 [57584] 8 990399 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1697]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1697_0, step_1697_1, step_1697_2, step_1697_3, step_1697_4, step_1697_5]

theorem empty_1697 : search 184 [57584] 7 150591 3 9 5 9 [0] = [] := by
  rw [shape_1697]
  rw [leaf_1698, leaf_1699, leaf_1700, leaf_1701]
  rfl
