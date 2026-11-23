import Conway.Z11Kernel
import Conway.Z11Kernel.E1950
import Conway.Z11Kernel.E1981
import Conway.Z11Kernel.L1999

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1949 : rowOpen [57584] 3 51 8 18 [4] = true := by
  decide +kernel

theorem step_1949_0 : step 0 [57584] 3 51 8 18 5 [4] = some (4, 51, 8, 18, 5, [4]) := by
  decide +kernel

theorem step_1949_1 : step 1 [57584] 3 51 8 18 5 [4] = some (4, 267, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1949_2 : step 2 [57584] 3 51 8 18 5 [4] = some (4, 483, 6, 14, 5, [0]) := by
  decide +kernel

theorem step_1949_3 : step 3 [57584] 3 51 8 18 5 [4] = none := by
  decide +kernel

theorem step_1949_4 : step 4 [57584] 3 51 8 18 5 [4] = none := by
  decide +kernel

theorem step_1949_5 : step 5 [57584] 3 51 8 18 5 [4] = none := by
  decide +kernel

theorem shape_1949 : search 188 [57584] 3 51 8 18 5 9 [4] =
    (((((search 187 [57584] 4 51 8 18 5 9 [4] ++ search 187 [57584] 4 267 7 17 5 9 [2]) ++ search 187 [57584] 4 483 6 14 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1949]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1949_0, step_1949_1, step_1949_2, step_1949_3, step_1949_4, step_1949_5]

theorem empty_1949 : search 188 [57584] 3 51 8 18 5 9 [4] = [] := by
  rw [shape_1949]
  rw [empty_1950, empty_1981, leaf_1999]
  rfl
