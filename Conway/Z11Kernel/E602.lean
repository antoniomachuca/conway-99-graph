import Conway.Z11Kernel
import Conway.Z11Kernel.L603
import Conway.Z11Kernel.L604
import Conway.Z11Kernel.L605

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_602 : rowOpen [112014] 7 94011 3 5 [0] = true := by
  decide +kernel

theorem step_602_0 : step 0 [112014] 7 94011 3 5 5 [0] = some (8, 94011, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_602_1 : step 1 [112014] 7 94011 3 5 5 [0] = some (8, 373947, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_602_2 : step 2 [112014] 7 94011 3 5 5 [0] = some (8, 653883, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_602_3 : step 3 [112014] 7 94011 3 5 5 [0] = none := by
  decide +kernel

theorem step_602_4 : step 4 [112014] 7 94011 3 5 5 [0] = none := by
  decide +kernel

theorem step_602_5 : step 5 [112014] 7 94011 3 5 5 [0] = none := by
  decide +kernel

theorem shape_602 : search 184 [112014] 7 94011 3 5 5 9 [0] =
    (((((search 183 [112014] 8 94011 3 5 5 9 [0] ++ search 183 [112014] 8 373947 2 4 5 9 [0]) ++ search 183 [112014] 8 653883 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_602]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_602_0, step_602_1, step_602_2, step_602_3, step_602_4, step_602_5]

theorem empty_602 : search 184 [112014] 7 94011 3 5 5 9 [0] = [] := by
  rw [shape_602]
  rw [leaf_603, leaf_604, leaf_605]
  rfl
