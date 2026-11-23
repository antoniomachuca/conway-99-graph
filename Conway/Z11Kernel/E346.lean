import Conway.Z11Kernel
import Conway.Z11Kernel.L347
import Conway.Z11Kernel.L348
import Conway.Z11Kernel.L349

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_346 : rowOpen [112014] 7 142611 3 5 [0] = true := by
  decide +kernel

theorem step_346_0 : step 0 [112014] 7 142611 3 5 5 [0] = some (8, 142611, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_346_1 : step 1 [112014] 7 142611 3 5 5 [0] = some (8, 422547, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_346_2 : step 2 [112014] 7 142611 3 5 5 [0] = some (8, 702483, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_346_3 : step 3 [112014] 7 142611 3 5 5 [0] = none := by
  decide +kernel

theorem step_346_4 : step 4 [112014] 7 142611 3 5 5 [0] = none := by
  decide +kernel

theorem step_346_5 : step 5 [112014] 7 142611 3 5 5 [0] = none := by
  decide +kernel

theorem shape_346 : search 184 [112014] 7 142611 3 5 5 9 [0] =
    (((((search 183 [112014] 8 142611 3 5 5 9 [0] ++ search 183 [112014] 8 422547 2 4 5 9 [0]) ++ search 183 [112014] 8 702483 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_346]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_346_0, step_346_1, step_346_2, step_346_3, step_346_4, step_346_5]

theorem empty_346 : search 184 [112014] 7 142611 3 5 5 9 [0] = [] := by
  rw [shape_346]
  rw [leaf_347, leaf_348, leaf_349]
  rfl
