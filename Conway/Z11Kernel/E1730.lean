import Conway.Z11Kernel
import Conway.Z11Kernel.L1731
import Conway.Z11Kernel.L1732
import Conway.Z11Kernel.L1733
import Conway.Z11Kernel.E1734

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1730 : rowOpen [57584] 8 299631 3 9 [0] = true := by
  decide +kernel

theorem step_1730_0 : step 0 [57584] 8 299631 3 9 5 [0] = some (9, 299631, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1730_1 : step 1 [57584] 8 299631 3 9 5 [0] = some (9, 1979247, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_1730_2 : step 2 [57584] 8 299631 3 9 5 [0] = some (9, 3658863, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_1730_3 : step 3 [57584] 8 299631 3 9 5 [0] = some (9, 5338479, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1730_4 : step 4 [57584] 8 299631 3 9 5 [0] = none := by
  decide +kernel

theorem step_1730_5 : step 5 [57584] 8 299631 3 9 5 [0] = none := by
  decide +kernel

theorem shape_1730 : search 183 [57584] 8 299631 3 9 5 9 [0] =
    (((((search 182 [57584] 9 299631 3 9 5 9 [0] ++ search 182 [57584] 9 1979247 2 8 5 9 [0]) ++ search 182 [57584] 9 3658863 1 5 5 9 [0]) ++ search 182 [57584] 9 5338479 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1730]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1730_0, step_1730_1, step_1730_2, step_1730_3, step_1730_4, step_1730_5]

theorem empty_1730 : search 183 [57584] 8 299631 3 9 5 9 [0] = [] := by
  rw [shape_1730]
  rw [leaf_1731, leaf_1732, leaf_1733, empty_1734]
  rfl
