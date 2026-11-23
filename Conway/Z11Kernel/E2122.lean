import Conway.Z11Kernel
import Conway.Z11Kernel.L2123
import Conway.Z11Kernel.E2124
import Conway.Z11Kernel.L2169
import Conway.Z11Kernel.E2170

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2122 : rowOpen [336194] 5 1552 7 15 [5] = true := by
  decide +kernel

theorem step_2122_0 : step 0 [336194] 5 1552 7 15 5 [5] = some (6, 1552, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_2122_1 : step 1 [336194] 5 1552 7 15 5 [5] = some (6, 9328, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_2122_2 : step 2 [336194] 5 1552 7 15 5 [5] = some (6, 17104, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_2122_3 : step 3 [336194] 5 1552 7 15 5 [5] = some (6, 24880, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_2122_4 : step 4 [336194] 5 1552 7 15 5 [5] = none := by
  decide +kernel

theorem step_2122_5 : step 5 [336194] 5 1552 7 15 5 [5] = none := by
  decide +kernel

theorem shape_2122 : search 186 [336194] 5 1552 7 15 5 9 [5] =
    (((((search 185 [336194] 6 1552 7 15 5 9 [5] ++ search 185 [336194] 6 9328 6 14 5 9 [4]) ++ search 185 [336194] 6 17104 5 11 5 9 [3]) ++ search 185 [336194] 6 24880 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2122]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2122_0, step_2122_1, step_2122_2, step_2122_3, step_2122_4, step_2122_5]

theorem empty_2122 : search 186 [336194] 5 1552 7 15 5 9 [5] = [] := by
  rw [shape_2122]
  rw [leaf_2123, empty_2124, leaf_2169, empty_2170]
  rfl
