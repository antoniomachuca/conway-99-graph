import Conway.Z11Kernel
import Conway.Z11Kernel.E1951
import Conway.Z11Kernel.E1964
import Conway.Z11Kernel.L1980

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1950 : rowOpen [57584] 4 51 8 18 [4] = true := by
  decide +kernel

theorem step_1950_0 : step 0 [57584] 4 51 8 18 5 [4] = some (5, 51, 8, 18, 5, [4]) := by
  decide +kernel

theorem step_1950_1 : step 1 [57584] 4 51 8 18 5 [4] = some (5, 1347, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1950_2 : step 2 [57584] 4 51 8 18 5 [4] = some (5, 2643, 6, 14, 5, [0]) := by
  decide +kernel

theorem step_1950_3 : step 3 [57584] 4 51 8 18 5 [4] = none := by
  decide +kernel

theorem step_1950_4 : step 4 [57584] 4 51 8 18 5 [4] = none := by
  decide +kernel

theorem step_1950_5 : step 5 [57584] 4 51 8 18 5 [4] = none := by
  decide +kernel

theorem shape_1950 : search 187 [57584] 4 51 8 18 5 9 [4] =
    (((((search 186 [57584] 5 51 8 18 5 9 [4] ++ search 186 [57584] 5 1347 7 17 5 9 [2]) ++ search 186 [57584] 5 2643 6 14 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1950]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1950_0, step_1950_1, step_1950_2, step_1950_3, step_1950_4, step_1950_5]

theorem empty_1950 : search 187 [57584] 4 51 8 18 5 9 [4] = [] := by
  rw [shape_1950]
  rw [empty_1951, empty_1964, leaf_1980]
  rfl
