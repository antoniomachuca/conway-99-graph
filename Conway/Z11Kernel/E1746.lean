import Conway.Z11Kernel
import Conway.Z11Kernel.L1747
import Conway.Z11Kernel.E1748
import Conway.Z11Kernel.L1754
import Conway.Z11Kernel.L1755

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1746 : rowOpen [57584] 4 471 8 20 [6] = true := by
  decide +kernel

theorem step_1746_0 : step 0 [57584] 4 471 8 20 5 [6] = some (5, 471, 8, 20, 5, [6]) := by
  decide +kernel

theorem step_1746_1 : step 1 [57584] 4 471 8 20 5 [6] = some (5, 1767, 7, 19, 5, [4]) := by
  decide +kernel

theorem step_1746_2 : step 2 [57584] 4 471 8 20 5 [6] = some (5, 3063, 6, 16, 5, [2]) := by
  decide +kernel

theorem step_1746_3 : step 3 [57584] 4 471 8 20 5 [6] = some (5, 4359, 5, 11, 5, [0]) := by
  decide +kernel

theorem step_1746_4 : step 4 [57584] 4 471 8 20 5 [6] = none := by
  decide +kernel

theorem step_1746_5 : step 5 [57584] 4 471 8 20 5 [6] = none := by
  decide +kernel

theorem shape_1746 : search 187 [57584] 4 471 8 20 5 9 [6] =
    (((((search 186 [57584] 5 471 8 20 5 9 [6] ++ search 186 [57584] 5 1767 7 19 5 9 [4]) ++ search 186 [57584] 5 3063 6 16 5 9 [2]) ++ search 186 [57584] 5 4359 5 11 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1746]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1746_0, step_1746_1, step_1746_2, step_1746_3, step_1746_4, step_1746_5]

theorem empty_1746 : search 187 [57584] 4 471 8 20 5 9 [6] = [] := by
  rw [shape_1746]
  rw [leaf_1747, empty_1748, leaf_1754, leaf_1755]
  rfl
