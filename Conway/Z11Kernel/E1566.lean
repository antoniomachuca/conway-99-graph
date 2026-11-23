import Conway.Z11Kernel
import Conway.Z11Kernel.L1567
import Conway.Z11Kernel.E1568
import Conway.Z11Kernel.L1572

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1566 : rowOpen [2015844] 6 10420 4 6 [4] = true := by
  decide +kernel

theorem step_1566_0 : step 0 [2015844] 6 10420 4 6 5 [4] = some (7, 10420, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1566_1 : step 1 [2015844] 6 10420 4 6 5 [4] = some (7, 57076, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1566_2 : step 2 [2015844] 6 10420 4 6 5 [4] = some (7, 103732, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_1566_3 : step 3 [2015844] 6 10420 4 6 5 [4] = none := by
  decide +kernel

theorem step_1566_4 : step 4 [2015844] 6 10420 4 6 5 [4] = none := by
  decide +kernel

theorem step_1566_5 : step 5 [2015844] 6 10420 4 6 5 [4] = none := by
  decide +kernel

theorem shape_1566 : search 185 [2015844] 6 10420 4 6 5 9 [4] =
    (((((search 184 [2015844] 7 10420 4 6 5 9 [4] ++ search 184 [2015844] 7 57076 3 5 5 9 [3]) ++ search 184 [2015844] 7 103732 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1566]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1566_0, step_1566_1, step_1566_2, step_1566_3, step_1566_4, step_1566_5]

theorem empty_1566 : search 185 [2015844] 6 10420 4 6 5 9 [4] = [] := by
  rw [shape_1566]
  rw [leaf_1567, empty_1568, leaf_1572]
  rfl
