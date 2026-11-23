import Conway.Z11Kernel
import Conway.Z11Kernel.L375
import Conway.Z11Kernel.L376
import Conway.Z11Kernel.L377
import Conway.Z11Kernel.E378

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_374 : rowOpen [112014] 8 64851 3 9 [0] = true := by
  decide +kernel

theorem step_374_0 : step 0 [112014] 8 64851 3 9 5 [0] = some (9, 64851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_374_1 : step 1 [112014] 8 64851 3 9 5 [0] = some (9, 1744467, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_374_2 : step 2 [112014] 8 64851 3 9 5 [0] = some (9, 3424083, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_374_3 : step 3 [112014] 8 64851 3 9 5 [0] = some (9, 5103699, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_374_4 : step 4 [112014] 8 64851 3 9 5 [0] = none := by
  decide +kernel

theorem step_374_5 : step 5 [112014] 8 64851 3 9 5 [0] = none := by
  decide +kernel

theorem shape_374 : search 183 [112014] 8 64851 3 9 5 9 [0] =
    (((((search 182 [112014] 9 64851 3 9 5 9 [0] ++ search 182 [112014] 9 1744467 2 8 5 9 [0]) ++ search 182 [112014] 9 3424083 1 5 5 9 [0]) ++ search 182 [112014] 9 5103699 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_374]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_374_0, step_374_1, step_374_2, step_374_3, step_374_4, step_374_5]

theorem empty_374 : search 183 [112014] 8 64851 3 9 5 9 [0] = [] := by
  rw [shape_374]
  rw [leaf_375, leaf_376, leaf_377, empty_378]
  rfl
