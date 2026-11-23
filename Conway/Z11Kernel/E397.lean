import Conway.Z11Kernel
import Conway.Z11Kernel.L398
import Conway.Z11Kernel.L399
import Conway.Z11Kernel.E400

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_397 : rowOpen [112014] 6 3939 5 9 [4] = true := by
  decide +kernel

theorem step_397_0 : step 0 [112014] 6 3939 5 9 5 [4] = some (7, 3939, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_397_1 : step 1 [112014] 6 3939 5 9 5 [4] = some (7, 50595, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_397_2 : step 2 [112014] 6 3939 5 9 5 [4] = some (7, 97251, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_397_3 : step 3 [112014] 6 3939 5 9 5 [4] = none := by
  decide +kernel

theorem step_397_4 : step 4 [112014] 6 3939 5 9 5 [4] = none := by
  decide +kernel

theorem step_397_5 : step 5 [112014] 6 3939 5 9 5 [4] = none := by
  decide +kernel

theorem shape_397 : search 185 [112014] 6 3939 5 9 5 9 [4] =
    (((((search 184 [112014] 7 3939 5 9 5 9 [4] ++ search 184 [112014] 7 50595 4 8 5 9 [2]) ++ search 184 [112014] 7 97251 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_397]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_397_0, step_397_1, step_397_2, step_397_3, step_397_4, step_397_5]

theorem empty_397 : search 185 [112014] 6 3939 5 9 5 9 [4] = [] := by
  rw [shape_397]
  rw [leaf_398, leaf_399, empty_400]
  rfl
