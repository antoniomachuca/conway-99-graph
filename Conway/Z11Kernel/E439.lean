import Conway.Z11Kernel
import Conway.Z11Kernel.E440
import Conway.Z11Kernel.L461
import Conway.Z11Kernel.E462

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_439 : rowOpen [112014] 5 2859 5 13 [4] = true := by
  decide +kernel

theorem step_439_0 : step 0 [112014] 5 2859 5 13 5 [4] = some (6, 2859, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_439_1 : step 1 [112014] 5 2859 5 13 5 [4] = some (6, 10635, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_439_2 : step 2 [112014] 5 2859 5 13 5 [4] = some (6, 18411, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_439_3 : step 3 [112014] 5 2859 5 13 5 [4] = none := by
  decide +kernel

theorem step_439_4 : step 4 [112014] 5 2859 5 13 5 [4] = none := by
  decide +kernel

theorem step_439_5 : step 5 [112014] 5 2859 5 13 5 [4] = none := by
  decide +kernel

theorem shape_439 : search 186 [112014] 5 2859 5 13 5 9 [4] =
    (((((search 185 [112014] 6 2859 5 13 5 9 [4] ++ search 185 [112014] 6 10635 4 12 5 9 [2]) ++ search 185 [112014] 6 18411 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_439]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_439_0, step_439_1, step_439_2, step_439_3, step_439_4, step_439_5]

theorem empty_439 : search 186 [112014] 5 2859 5 13 5 9 [4] = [] := by
  rw [shape_439]
  rw [empty_440, leaf_461, empty_462]
  rfl
