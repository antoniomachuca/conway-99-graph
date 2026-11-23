import Conway.Z11Kernel
import Conway.Z11Kernel.L1984
import Conway.Z11Kernel.L1985
import Conway.Z11Kernel.E1986

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1983 : rowOpen [57584] 6 267 7 17 [2] = true := by
  decide +kernel

theorem step_1983_0 : step 0 [57584] 6 267 7 17 5 [2] = some (7, 267, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1983_1 : step 1 [57584] 6 267 7 17 5 [2] = some (7, 46923, 6, 16, 5, [1]) := by
  decide +kernel

theorem step_1983_2 : step 2 [57584] 6 267 7 17 5 [2] = some (7, 93579, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1983_3 : step 3 [57584] 6 267 7 17 5 [2] = none := by
  decide +kernel

theorem step_1983_4 : step 4 [57584] 6 267 7 17 5 [2] = none := by
  decide +kernel

theorem step_1983_5 : step 5 [57584] 6 267 7 17 5 [2] = none := by
  decide +kernel

theorem shape_1983 : search 185 [57584] 6 267 7 17 5 9 [2] =
    (((((search 184 [57584] 7 267 7 17 5 9 [2] ++ search 184 [57584] 7 46923 6 16 5 9 [1]) ++ search 184 [57584] 7 93579 5 13 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1983]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1983_0, step_1983_1, step_1983_2, step_1983_3, step_1983_4, step_1983_5]

theorem empty_1983 : search 185 [57584] 6 267 7 17 5 9 [2] = [] := by
  rw [shape_1983]
  rw [leaf_1984, leaf_1985, empty_1986]
  rfl
