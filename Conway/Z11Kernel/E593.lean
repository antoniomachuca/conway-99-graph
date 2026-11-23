import Conway.Z11Kernel
import Conway.Z11Kernel.L594
import Conway.Z11Kernel.L595
import Conway.Z11Kernel.L596

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_593 : rowOpen [112014] 7 4371 3 5 [0] = true := by
  decide +kernel

theorem step_593_0 : step 0 [112014] 7 4371 3 5 5 [0] = some (8, 4371, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_593_1 : step 1 [112014] 7 4371 3 5 5 [0] = some (8, 284307, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_593_2 : step 2 [112014] 7 4371 3 5 5 [0] = some (8, 564243, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_593_3 : step 3 [112014] 7 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_593_4 : step 4 [112014] 7 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_593_5 : step 5 [112014] 7 4371 3 5 5 [0] = none := by
  decide +kernel

theorem shape_593 : search 184 [112014] 7 4371 3 5 5 9 [0] =
    (((((search 183 [112014] 8 4371 3 5 5 9 [0] ++ search 183 [112014] 8 284307 2 4 5 9 [0]) ++ search 183 [112014] 8 564243 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_593]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_593_0, step_593_1, step_593_2, step_593_3, step_593_4, step_593_5]

theorem empty_593 : search 184 [112014] 7 4371 3 5 5 9 [0] = [] := by
  rw [shape_593]
  rw [leaf_594, leaf_595, leaf_596]
  rfl
