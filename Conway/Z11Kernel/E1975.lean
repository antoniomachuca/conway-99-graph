import Conway.Z11Kernel
import Conway.Z11Kernel.L1976
import Conway.Z11Kernel.L1977
import Conway.Z11Kernel.L1978
import Conway.Z11Kernel.L1979

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1975 : rowOpen [57584] 7 16899 5 13 [0] = true := by
  decide +kernel

theorem step_1975_0 : step 0 [57584] 7 16899 5 13 5 [0] = some (8, 16899, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1975_1 : step 1 [57584] 7 16899 5 13 5 [0] = some (8, 296835, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1975_2 : step 2 [57584] 7 16899 5 13 5 [0] = some (8, 576771, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1975_3 : step 3 [57584] 7 16899 5 13 5 [0] = some (8, 856707, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1975_4 : step 4 [57584] 7 16899 5 13 5 [0] = none := by
  decide +kernel

theorem step_1975_5 : step 5 [57584] 7 16899 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1975 : search 184 [57584] 7 16899 5 13 5 9 [0] =
    (((((search 183 [57584] 8 16899 5 13 5 9 [0] ++ search 183 [57584] 8 296835 4 12 5 9 [0]) ++ search 183 [57584] 8 576771 3 9 5 9 [0]) ++ search 183 [57584] 8 856707 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1975]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1975_0, step_1975_1, step_1975_2, step_1975_3, step_1975_4, step_1975_5]

theorem empty_1975 : search 184 [57584] 7 16899 5 13 5 9 [0] = [] := by
  rw [shape_1975]
  rw [leaf_1976, leaf_1977, leaf_1978, leaf_1979]
  rfl
