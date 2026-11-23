import Conway.Z11Kernel
import Conway.Z11Kernel.L1630
import Conway.Z11Kernel.L1631
import Conway.Z11Kernel.L1632

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1629 : rowOpen [57584] 7 158547 2 4 [0] = true := by
  decide +kernel

theorem step_1629_0 : step 0 [57584] 7 158547 2 4 5 [0] = some (8, 158547, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1629_1 : step 1 [57584] 7 158547 2 4 5 [0] = some (8, 438483, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_1629_2 : step 2 [57584] 7 158547 2 4 5 [0] = some (8, 718419, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1629_3 : step 3 [57584] 7 158547 2 4 5 [0] = none := by
  decide +kernel

theorem step_1629_4 : step 4 [57584] 7 158547 2 4 5 [0] = none := by
  decide +kernel

theorem step_1629_5 : step 5 [57584] 7 158547 2 4 5 [0] = none := by
  decide +kernel

theorem shape_1629 : search 184 [57584] 7 158547 2 4 5 9 [0] =
    (((((search 183 [57584] 8 158547 2 4 5 9 [0] ++ search 183 [57584] 8 438483 1 3 5 9 [0]) ++ search 183 [57584] 8 718419 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1629]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1629_0, step_1629_1, step_1629_2, step_1629_3, step_1629_4, step_1629_5]

theorem empty_1629 : search 184 [57584] 7 158547 2 4 5 9 [0] = [] := by
  rw [shape_1629]
  rw [leaf_1630, leaf_1631, leaf_1632]
  rfl
