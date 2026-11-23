import Conway.Z11Kernel
import Conway.Z11Kernel.E1982
import Conway.Z11Kernel.L1998

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1981 : rowOpen [57584] 4 267 7 17 [2] = true := by
  decide +kernel

theorem step_1981_0 : step 0 [57584] 4 267 7 17 5 [2] = some (5, 267, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1981_1 : step 1 [57584] 4 267 7 17 5 [2] = some (5, 1563, 6, 16, 5, [0]) := by
  decide +kernel

theorem step_1981_2 : step 2 [57584] 4 267 7 17 5 [2] = none := by
  decide +kernel

theorem step_1981_3 : step 3 [57584] 4 267 7 17 5 [2] = none := by
  decide +kernel

theorem step_1981_4 : step 4 [57584] 4 267 7 17 5 [2] = none := by
  decide +kernel

theorem step_1981_5 : step 5 [57584] 4 267 7 17 5 [2] = none := by
  decide +kernel

theorem shape_1981 : search 187 [57584] 4 267 7 17 5 9 [2] =
    (((((search 186 [57584] 5 267 7 17 5 9 [2] ++ search 186 [57584] 5 1563 6 16 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1981]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1981_0, step_1981_1, step_1981_2, step_1981_3, step_1981_4, step_1981_5]

theorem empty_1981 : search 187 [57584] 4 267 7 17 5 9 [2] = [] := by
  rw [shape_1981]
  rw [empty_1982, leaf_1998]
  rfl
