import Conway.Z11Kernel
import Conway.Z11Kernel.L1876
import Conway.Z11Kernel.E1877
import Conway.Z11Kernel.L1882

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1875 : rowOpen [57584, 4060599] 2 3 11 25 [13, 13] = true := by
  decide +kernel

theorem step_1875_0 : step 0 [57584, 4060599] 2 3 11 25 5 [13, 13] = some (3, 3, 11, 25, 5, [13, 13]) := by
  decide +kernel

theorem step_1875_1 : step 1 [57584, 4060599] 2 3 11 25 5 [13, 13] = none := by
  decide +kernel

theorem step_1875_2 : step 2 [57584, 4060599] 2 3 11 25 5 [13, 13] = some (3, 75, 9, 19, 5, [7, 13]) := by
  decide +kernel

theorem step_1875_3 : step 3 [57584, 4060599] 2 3 11 25 5 [13, 13] = none := by
  decide +kernel

theorem step_1875_4 : step 4 [57584, 4060599] 2 3 11 25 5 [13, 13] = some (3, 147, 7, 5, 5, [1, 13]) := by
  decide +kernel

theorem step_1875_5 : step 5 [57584, 4060599] 2 3 11 25 5 [13, 13] = none := by
  decide +kernel

theorem shape_1875 : search 181 [57584, 4060599] 2 3 11 25 5 9 [13, 13] =
    (((((search 180 [57584, 4060599] 3 3 11 25 5 9 [13, 13] ++ []) ++ search 180 [57584, 4060599] 3 75 9 19 5 9 [7, 13]) ++ []) ++ search 180 [57584, 4060599] 3 147 7 5 5 9 [1, 13]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1875]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1875_0, step_1875_1, step_1875_2, step_1875_3, step_1875_4, step_1875_5]

theorem empty_1875 : search 181 [57584, 4060599] 2 3 11 25 5 9 [13, 13] = [] := by
  rw [shape_1875]
  rw [leaf_1876, empty_1877, leaf_1882]
  rfl
