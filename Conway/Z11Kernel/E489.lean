import Conway.Z11Kernel
import Conway.Z11Kernel.L490
import Conway.Z11Kernel.L491
import Conway.Z11Kernel.L492

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_489 : rowOpen [112014] 7 140451 3 5 [0] = true := by
  decide +kernel

theorem step_489_0 : step 0 [112014] 7 140451 3 5 5 [0] = some (8, 140451, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_489_1 : step 1 [112014] 7 140451 3 5 5 [0] = some (8, 420387, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_489_2 : step 2 [112014] 7 140451 3 5 5 [0] = some (8, 700323, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_489_3 : step 3 [112014] 7 140451 3 5 5 [0] = none := by
  decide +kernel

theorem step_489_4 : step 4 [112014] 7 140451 3 5 5 [0] = none := by
  decide +kernel

theorem step_489_5 : step 5 [112014] 7 140451 3 5 5 [0] = none := by
  decide +kernel

theorem shape_489 : search 184 [112014] 7 140451 3 5 5 9 [0] =
    (((((search 183 [112014] 8 140451 3 5 5 9 [0] ++ search 183 [112014] 8 420387 2 4 5 9 [0]) ++ search 183 [112014] 8 700323 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_489]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_489_0, step_489_1, step_489_2, step_489_3, step_489_4, step_489_5]

theorem empty_489 : search 184 [112014] 7 140451 3 5 5 9 [0] = [] := by
  rw [shape_489]
  rw [leaf_490, leaf_491, leaf_492]
  rfl
