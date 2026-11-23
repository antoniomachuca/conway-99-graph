import Conway.Z11Kernel
import Conway.Z11Kernel.E1606
import Conway.Z11Kernel.E1801
import Conway.Z11Kernel.L2001

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1605 : rowOpen [57584] 1 3 11 25 [13] = true := by
  decide +kernel

theorem step_1605_0 : step 0 [57584] 1 3 11 25 5 [13] = some (2, 3, 11, 25, 5, [13]) := by
  decide +kernel

theorem step_1605_1 : step 1 [57584] 1 3 11 25 5 [13] = none := by
  decide +kernel

theorem step_1605_2 : step 2 [57584] 1 3 11 25 5 [13] = some (2, 15, 9, 19, 5, [7]) := by
  decide +kernel

theorem step_1605_3 : step 3 [57584] 1 3 11 25 5 [13] = none := by
  decide +kernel

theorem step_1605_4 : step 4 [57584] 1 3 11 25 5 [13] = some (2, 27, 7, 5, 5, [1]) := by
  decide +kernel

theorem step_1605_5 : step 5 [57584] 1 3 11 25 5 [13] = none := by
  decide +kernel

theorem shape_1605 : search 190 [57584] 1 3 11 25 5 9 [13] =
    (((((search 189 [57584] 2 3 11 25 5 9 [13] ++ []) ++ search 189 [57584] 2 15 9 19 5 9 [7]) ++ []) ++ search 189 [57584] 2 27 7 5 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1605]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1605_0, step_1605_1, step_1605_2, step_1605_3, step_1605_4, step_1605_5]

theorem empty_1605 : search 190 [57584] 1 3 11 25 5 9 [13] = [] := by
  rw [shape_1605]
  rw [empty_1606, empty_1801, leaf_2001]
  rfl
