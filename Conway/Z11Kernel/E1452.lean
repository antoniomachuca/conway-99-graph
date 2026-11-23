import Conway.Z11Kernel
import Conway.Z11Kernel.L1453
import Conway.Z11Kernel.E1454
import Conway.Z11Kernel.L1475

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1452 : rowOpen [345264] 6 1780 4 6 [2] = true := by
  decide +kernel

theorem step_1452_0 : step 0 [345264] 6 1780 4 6 5 [2] = some (7, 1780, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1452_1 : step 1 [345264] 6 1780 4 6 5 [2] = some (7, 48436, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1452_2 : step 2 [345264] 6 1780 4 6 5 [2] = some (7, 95092, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1452_3 : step 3 [345264] 6 1780 4 6 5 [2] = none := by
  decide +kernel

theorem step_1452_4 : step 4 [345264] 6 1780 4 6 5 [2] = none := by
  decide +kernel

theorem step_1452_5 : step 5 [345264] 6 1780 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1452 : search 185 [345264] 6 1780 4 6 5 9 [2] =
    (((((search 184 [345264] 7 1780 4 6 5 9 [2] ++ search 184 [345264] 7 48436 3 5 5 9 [1]) ++ search 184 [345264] 7 95092 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1452]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1452_0, step_1452_1, step_1452_2, step_1452_3, step_1452_4, step_1452_5]

theorem empty_1452 : search 185 [345264] 6 1780 4 6 5 9 [2] = [] := by
  rw [shape_1452]
  rw [leaf_1453, empty_1454, leaf_1475]
  rfl
