import Conway.Z11Kernel
import Conway.Z11Kernel.L351
import Conway.Z11Kernel.L352
import Conway.Z11Kernel.E353

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_350 : rowOpen [112014] 6 10419 5 13 [4] = true := by
  decide +kernel

theorem step_350_0 : step 0 [112014] 6 10419 5 13 5 [4] = some (7, 10419, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_350_1 : step 1 [112014] 6 10419 5 13 5 [4] = some (7, 57075, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_350_2 : step 2 [112014] 6 10419 5 13 5 [4] = some (7, 103731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_350_3 : step 3 [112014] 6 10419 5 13 5 [4] = none := by
  decide +kernel

theorem step_350_4 : step 4 [112014] 6 10419 5 13 5 [4] = none := by
  decide +kernel

theorem step_350_5 : step 5 [112014] 6 10419 5 13 5 [4] = none := by
  decide +kernel

theorem shape_350 : search 185 [112014] 6 10419 5 13 5 9 [4] =
    (((((search 184 [112014] 7 10419 5 13 5 9 [4] ++ search 184 [112014] 7 57075 4 12 5 9 [2]) ++ search 184 [112014] 7 103731 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_350]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_350_0, step_350_1, step_350_2, step_350_3, step_350_4, step_350_5]

theorem empty_350 : search 185 [112014] 6 10419 5 13 5 9 [4] = [] := by
  rw [shape_350]
  rw [leaf_351, leaf_352, empty_353]
  rfl
