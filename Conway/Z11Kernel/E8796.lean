import Conway.Z11Kernel
import Conway.Z11Kernel.L8797
import Conway.Z11Kernel.L8798
import Conway.Z11Kernel.L8799
import Conway.Z11Kernel.L8800
import Conway.Z11Kernel.L8801

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8796 : rowOpen [2015584] 3 14 10 24 [8] = true := by
  decide +kernel

theorem step_8796_0 : step 0 [2015584] 3 14 10 24 5 [8] = some (4, 14, 10, 24, 5, [8]) := by
  decide +kernel

theorem step_8796_1 : step 1 [2015584] 3 14 10 24 5 [8] = some (4, 230, 9, 23, 5, [7]) := by
  decide +kernel

theorem step_8796_2 : step 2 [2015584] 3 14 10 24 5 [8] = some (4, 446, 8, 20, 5, [6]) := by
  decide +kernel

theorem step_8796_3 : step 3 [2015584] 3 14 10 24 5 [8] = some (4, 662, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_8796_4 : step 4 [2015584] 3 14 10 24 5 [8] = some (4, 878, 6, 8, 5, [4]) := by
  decide +kernel

theorem step_8796_5 : step 5 [2015584] 3 14 10 24 5 [8] = none := by
  decide +kernel

theorem shape_8796 : search 188 [2015584] 3 14 10 24 5 9 [8] =
    (((((search 187 [2015584] 4 14 10 24 5 9 [8] ++ search 187 [2015584] 4 230 9 23 5 9 [7]) ++ search 187 [2015584] 4 446 8 20 5 9 [6]) ++ search 187 [2015584] 4 662 7 15 5 9 [5]) ++ search 187 [2015584] 4 878 6 8 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8796]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8796_0, step_8796_1, step_8796_2, step_8796_3, step_8796_4, step_8796_5]

theorem empty_8796 : search 188 [2015584] 3 14 10 24 5 9 [8] = [] := by
  rw [shape_8796]
  rw [leaf_8797, leaf_8798, leaf_8799, leaf_8800, leaf_8801]
  rfl
