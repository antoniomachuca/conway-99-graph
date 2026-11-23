import Conway.Z11Kernel
import Conway.Z11Kernel.E1802
import Conway.Z11Kernel.E1949
import Conway.Z11Kernel.L2000

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1801 : rowOpen [57584] 2 15 9 19 [7] = true := by
  decide +kernel

theorem step_1801_0 : step 0 [57584] 2 15 9 19 5 [7] = some (3, 15, 9, 19, 5, [7]) := by
  decide +kernel

theorem step_1801_1 : step 1 [57584] 2 15 9 19 5 [7] = some (3, 51, 8, 18, 5, [4]) := by
  decide +kernel

theorem step_1801_2 : step 2 [57584] 2 15 9 19 5 [7] = some (3, 87, 7, 15, 5, [1]) := by
  decide +kernel

theorem step_1801_3 : step 3 [57584] 2 15 9 19 5 [7] = none := by
  decide +kernel

theorem step_1801_4 : step 4 [57584] 2 15 9 19 5 [7] = none := by
  decide +kernel

theorem step_1801_5 : step 5 [57584] 2 15 9 19 5 [7] = none := by
  decide +kernel

theorem shape_1801 : search 189 [57584] 2 15 9 19 5 9 [7] =
    (((((search 188 [57584] 3 15 9 19 5 9 [7] ++ search 188 [57584] 3 51 8 18 5 9 [4]) ++ search 188 [57584] 3 87 7 15 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1801]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1801_0, step_1801_1, step_1801_2, step_1801_3, step_1801_4, step_1801_5]

theorem empty_1801 : search 189 [57584] 2 15 9 19 5 9 [7] = [] := by
  rw [shape_1801]
  rw [empty_1802, empty_1949, leaf_2000]
  rfl
