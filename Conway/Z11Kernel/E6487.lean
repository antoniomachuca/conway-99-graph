import Conway.Z11Kernel
import Conway.Z11Kernel.L6488
import Conway.Z11Kernel.L6489
import Conway.Z11Kernel.L6490
import Conway.Z11Kernel.L6491
import Conway.Z11Kernel.E6492

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6487 : rowOpen [2015584, 3519074] 7 63938 6 20 [6, 4] = true := by
  decide +kernel

theorem step_6487_0 : step 0 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = some (8, 63938, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_6487_1 : step 1 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = some (8, 343874, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_6487_2 : step 2 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = some (8, 623810, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_6487_3 : step 3 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = some (8, 903746, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_6487_4 : step 4 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = some (8, 1183682, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6487_5 : step 5 [2015584, 3519074] 7 63938 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_6487 : search 176 [2015584, 3519074] 7 63938 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3519074] 8 63938 6 20 5 9 [6, 4] ++ search 175 [2015584, 3519074] 8 343874 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3519074] 8 623810 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3519074] 8 903746 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3519074] 8 1183682 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6487]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6487_0, step_6487_1, step_6487_2, step_6487_3, step_6487_4, step_6487_5]

theorem empty_6487 : search 176 [2015584, 3519074] 7 63938 6 20 5 9 [6, 4] = [] := by
  rw [shape_6487]
  rw [leaf_6488, leaf_6489, leaf_6490, leaf_6491, empty_6492]
  rfl
