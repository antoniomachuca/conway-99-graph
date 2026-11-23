import Conway.Z11Kernel
import Conway.Z11Kernel.L1650
import Conway.Z11Kernel.L1651
import Conway.Z11Kernel.L1652
import Conway.Z11Kernel.E1653
import Conway.Z11Kernel.L1670

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1649 : rowOpen [57584] 4 39 10 24 [10] = true := by
  decide +kernel

theorem step_1649_0 : step 0 [57584] 4 39 10 24 5 [10] = some (5, 39, 10, 24, 5, [10]) := by
  decide +kernel

theorem step_1649_1 : step 1 [57584] 4 39 10 24 5 [10] = some (5, 1335, 9, 23, 5, [8]) := by
  decide +kernel

theorem step_1649_2 : step 2 [57584] 4 39 10 24 5 [10] = some (5, 2631, 8, 20, 5, [6]) := by
  decide +kernel

theorem step_1649_3 : step 3 [57584] 4 39 10 24 5 [10] = some (5, 3927, 7, 15, 5, [4]) := by
  decide +kernel

theorem step_1649_4 : step 4 [57584] 4 39 10 24 5 [10] = some (5, 5223, 6, 8, 5, [2]) := by
  decide +kernel

theorem step_1649_5 : step 5 [57584] 4 39 10 24 5 [10] = none := by
  decide +kernel

theorem shape_1649 : search 187 [57584] 4 39 10 24 5 9 [10] =
    (((((search 186 [57584] 5 39 10 24 5 9 [10] ++ search 186 [57584] 5 1335 9 23 5 9 [8]) ++ search 186 [57584] 5 2631 8 20 5 9 [6]) ++ search 186 [57584] 5 3927 7 15 5 9 [4]) ++ search 186 [57584] 5 5223 6 8 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1649]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1649_0, step_1649_1, step_1649_2, step_1649_3, step_1649_4, step_1649_5]

theorem empty_1649 : search 187 [57584] 4 39 10 24 5 9 [10] = [] := by
  rw [shape_1649]
  rw [leaf_1650, leaf_1651, leaf_1652, empty_1653, leaf_1670]
  rfl
