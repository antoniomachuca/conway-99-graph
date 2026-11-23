import Conway.Z11Kernel
import Conway.Z11Kernel.E512
import Conway.Z11Kernel.L521
import Conway.Z11Kernel.L522
import Conway.Z11Kernel.L523

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_511 : rowOpen [112014] 7 62691 3 9 [0] = true := by
  decide +kernel

theorem step_511_0 : step 0 [112014] 7 62691 3 9 5 [0] = some (8, 62691, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_511_1 : step 1 [112014] 7 62691 3 9 5 [0] = some (8, 342627, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_511_2 : step 2 [112014] 7 62691 3 9 5 [0] = some (8, 622563, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_511_3 : step 3 [112014] 7 62691 3 9 5 [0] = some (8, 902499, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_511_4 : step 4 [112014] 7 62691 3 9 5 [0] = none := by
  decide +kernel

theorem step_511_5 : step 5 [112014] 7 62691 3 9 5 [0] = none := by
  decide +kernel

theorem shape_511 : search 184 [112014] 7 62691 3 9 5 9 [0] =
    (((((search 183 [112014] 8 62691 3 9 5 9 [0] ++ search 183 [112014] 8 342627 2 8 5 9 [0]) ++ search 183 [112014] 8 622563 1 5 5 9 [0]) ++ search 183 [112014] 8 902499 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_511]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_511_0, step_511_1, step_511_2, step_511_3, step_511_4, step_511_5]

theorem empty_511 : search 184 [112014] 7 62691 3 9 5 9 [0] = [] := by
  rw [shape_511]
  rw [empty_512, leaf_521, leaf_522, leaf_523]
  rfl
