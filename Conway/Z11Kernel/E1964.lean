import Conway.Z11Kernel
import Conway.Z11Kernel.E1965
import Conway.Z11Kernel.L1973
import Conway.Z11Kernel.E1974

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1964 : rowOpen [57584] 5 1347 7 17 [2] = true := by
  decide +kernel

theorem step_1964_0 : step 0 [57584] 5 1347 7 17 5 [2] = some (6, 1347, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1964_1 : step 1 [57584] 5 1347 7 17 5 [2] = some (6, 9123, 6, 16, 5, [1]) := by
  decide +kernel

theorem step_1964_2 : step 2 [57584] 5 1347 7 17 5 [2] = some (6, 16899, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1964_3 : step 3 [57584] 5 1347 7 17 5 [2] = none := by
  decide +kernel

theorem step_1964_4 : step 4 [57584] 5 1347 7 17 5 [2] = none := by
  decide +kernel

theorem step_1964_5 : step 5 [57584] 5 1347 7 17 5 [2] = none := by
  decide +kernel

theorem shape_1964 : search 186 [57584] 5 1347 7 17 5 9 [2] =
    (((((search 185 [57584] 6 1347 7 17 5 9 [2] ++ search 185 [57584] 6 9123 6 16 5 9 [1]) ++ search 185 [57584] 6 16899 5 13 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1964]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1964_0, step_1964_1, step_1964_2, step_1964_3, step_1964_4, step_1964_5]

theorem empty_1964 : search 186 [57584] 5 1347 7 17 5 9 [2] = [] := by
  rw [shape_1964]
  rw [empty_1965, leaf_1973, empty_1974]
  rfl
