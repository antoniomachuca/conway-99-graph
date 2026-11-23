import Conway.Z11Kernel
import Conway.Z11Kernel.L566
import Conway.Z11Kernel.L567
import Conway.Z11Kernel.L568
import Conway.Z11Kernel.E569

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_565 : rowOpen [112014] 8 49731 3 9 [0] = true := by
  decide +kernel

theorem step_565_0 : step 0 [112014] 8 49731 3 9 5 [0] = some (9, 49731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_565_1 : step 1 [112014] 8 49731 3 9 5 [0] = some (9, 1729347, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_565_2 : step 2 [112014] 8 49731 3 9 5 [0] = some (9, 3408963, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_565_3 : step 3 [112014] 8 49731 3 9 5 [0] = some (9, 5088579, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_565_4 : step 4 [112014] 8 49731 3 9 5 [0] = none := by
  decide +kernel

theorem step_565_5 : step 5 [112014] 8 49731 3 9 5 [0] = none := by
  decide +kernel

theorem shape_565 : search 183 [112014] 8 49731 3 9 5 9 [0] =
    (((((search 182 [112014] 9 49731 3 9 5 9 [0] ++ search 182 [112014] 9 1729347 2 8 5 9 [0]) ++ search 182 [112014] 9 3408963 1 5 5 9 [0]) ++ search 182 [112014] 9 5088579 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_565]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_565_0, step_565_1, step_565_2, step_565_3, step_565_4, step_565_5]

theorem empty_565 : search 183 [112014] 8 49731 3 9 5 9 [0] = [] := by
  rw [shape_565]
  rw [leaf_566, leaf_567, leaf_568, empty_569]
  rfl
