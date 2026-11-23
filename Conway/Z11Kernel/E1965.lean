import Conway.Z11Kernel
import Conway.Z11Kernel.L1966
import Conway.Z11Kernel.L1967
import Conway.Z11Kernel.E1968

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1965 : rowOpen [57584] 6 1347 7 17 [2] = true := by
  decide +kernel

theorem step_1965_0 : step 0 [57584] 6 1347 7 17 5 [2] = some (7, 1347, 7, 17, 5, [2]) := by
  decide +kernel

theorem step_1965_1 : step 1 [57584] 6 1347 7 17 5 [2] = some (7, 48003, 6, 16, 5, [1]) := by
  decide +kernel

theorem step_1965_2 : step 2 [57584] 6 1347 7 17 5 [2] = some (7, 94659, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1965_3 : step 3 [57584] 6 1347 7 17 5 [2] = none := by
  decide +kernel

theorem step_1965_4 : step 4 [57584] 6 1347 7 17 5 [2] = none := by
  decide +kernel

theorem step_1965_5 : step 5 [57584] 6 1347 7 17 5 [2] = none := by
  decide +kernel

theorem shape_1965 : search 185 [57584] 6 1347 7 17 5 9 [2] =
    (((((search 184 [57584] 7 1347 7 17 5 9 [2] ++ search 184 [57584] 7 48003 6 16 5 9 [1]) ++ search 184 [57584] 7 94659 5 13 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1965]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1965_0, step_1965_1, step_1965_2, step_1965_3, step_1965_4, step_1965_5]

theorem empty_1965 : search 185 [57584] 6 1347 7 17 5 9 [2] = [] := by
  rw [shape_1965]
  rw [leaf_1966, leaf_1967, empty_1968]
  rfl
