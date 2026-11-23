import Conway.Z11Kernel
import Conway.Z11Kernel.E485
import Conway.Z11Kernel.E493
import Conway.Z11Kernel.E509
import Conway.Z11Kernel.E524

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_484 : rowOpen [112014] 5 483 6 14 [6] = true := by
  decide +kernel

theorem step_484_0 : step 0 [112014] 5 483 6 14 5 [6] = some (6, 483, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_484_1 : step 1 [112014] 5 483 6 14 5 [6] = some (6, 8259, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_484_2 : step 2 [112014] 5 483 6 14 5 [6] = some (6, 16035, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_484_3 : step 3 [112014] 5 483 6 14 5 [6] = some (6, 23811, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_484_4 : step 4 [112014] 5 483 6 14 5 [6] = none := by
  decide +kernel

theorem step_484_5 : step 5 [112014] 5 483 6 14 5 [6] = none := by
  decide +kernel

theorem shape_484 : search 186 [112014] 5 483 6 14 5 9 [6] =
    (((((search 185 [112014] 6 483 6 14 5 9 [6] ++ search 185 [112014] 6 8259 5 13 5 9 [4]) ++ search 185 [112014] 6 16035 4 10 5 9 [2]) ++ search 185 [112014] 6 23811 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_484]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_484_0, step_484_1, step_484_2, step_484_3, step_484_4, step_484_5]

theorem empty_484 : search 186 [112014] 5 483 6 14 5 9 [6] = [] := by
  rw [shape_484]
  rw [empty_485, empty_493, empty_509, empty_524]
  rfl
