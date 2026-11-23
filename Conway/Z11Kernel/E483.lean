import Conway.Z11Kernel
import Conway.Z11Kernel.E484
import Conway.Z11Kernel.E529
import Conway.Z11Kernel.E561
import Conway.Z11Kernel.E591

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_483 : rowOpen [112014] 4 483 6 14 [6] = true := by
  decide +kernel

theorem step_483_0 : step 0 [112014] 4 483 6 14 5 [6] = some (5, 483, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_483_1 : step 1 [112014] 4 483 6 14 5 [6] = some (5, 1779, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_483_2 : step 2 [112014] 4 483 6 14 5 [6] = some (5, 3075, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_483_3 : step 3 [112014] 4 483 6 14 5 [6] = some (5, 4371, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_483_4 : step 4 [112014] 4 483 6 14 5 [6] = none := by
  decide +kernel

theorem step_483_5 : step 5 [112014] 4 483 6 14 5 [6] = none := by
  decide +kernel

theorem shape_483 : search 187 [112014] 4 483 6 14 5 9 [6] =
    (((((search 186 [112014] 5 483 6 14 5 9 [6] ++ search 186 [112014] 5 1779 5 13 5 9 [4]) ++ search 186 [112014] 5 3075 4 10 5 9 [2]) ++ search 186 [112014] 5 4371 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_483]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_483_0, step_483_1, step_483_2, step_483_3, step_483_4, step_483_5]

theorem empty_483 : search 187 [112014] 4 483 6 14 5 9 [6] = [] := by
  rw [shape_483]
  rw [empty_484, empty_529, empty_561, empty_591]
  rfl
