import Conway.Z11Kernel
import Conway.Z11Kernel.E374
import Conway.Z11Kernel.L383
import Conway.Z11Kernel.L384
import Conway.Z11Kernel.E385

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_373 : rowOpen [112014] 7 64851 3 9 [0] = true := by
  decide +kernel

theorem step_373_0 : step 0 [112014] 7 64851 3 9 5 [0] = some (8, 64851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_373_1 : step 1 [112014] 7 64851 3 9 5 [0] = some (8, 344787, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_373_2 : step 2 [112014] 7 64851 3 9 5 [0] = some (8, 624723, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_373_3 : step 3 [112014] 7 64851 3 9 5 [0] = some (8, 904659, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_373_4 : step 4 [112014] 7 64851 3 9 5 [0] = none := by
  decide +kernel

theorem step_373_5 : step 5 [112014] 7 64851 3 9 5 [0] = none := by
  decide +kernel

theorem shape_373 : search 184 [112014] 7 64851 3 9 5 9 [0] =
    (((((search 183 [112014] 8 64851 3 9 5 9 [0] ++ search 183 [112014] 8 344787 2 8 5 9 [0]) ++ search 183 [112014] 8 624723 1 5 5 9 [0]) ++ search 183 [112014] 8 904659 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_373]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_373_0, step_373_1, step_373_2, step_373_3, step_373_4, step_373_5]

theorem empty_373 : search 184 [112014] 7 64851 3 9 5 9 [0] = [] := by
  rw [shape_373]
  rw [empty_374, leaf_383, leaf_384, empty_385]
  rfl
