import Conway.Z11Kernel
import Conway.Z11Kernel.L465
import Conway.Z11Kernel.L466
import Conway.Z11Kernel.L467
import Conway.Z11Kernel.E468

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_464 : rowOpen [112014] 8 18411 3 9 [0] = true := by
  decide +kernel

theorem step_464_0 : step 0 [112014] 8 18411 3 9 5 [0] = some (9, 18411, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_464_1 : step 1 [112014] 8 18411 3 9 5 [0] = some (9, 1698027, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_464_2 : step 2 [112014] 8 18411 3 9 5 [0] = some (9, 3377643, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_464_3 : step 3 [112014] 8 18411 3 9 5 [0] = some (9, 5057259, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_464_4 : step 4 [112014] 8 18411 3 9 5 [0] = none := by
  decide +kernel

theorem step_464_5 : step 5 [112014] 8 18411 3 9 5 [0] = none := by
  decide +kernel

theorem shape_464 : search 183 [112014] 8 18411 3 9 5 9 [0] =
    (((((search 182 [112014] 9 18411 3 9 5 9 [0] ++ search 182 [112014] 9 1698027 2 8 5 9 [0]) ++ search 182 [112014] 9 3377643 1 5 5 9 [0]) ++ search 182 [112014] 9 5057259 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_464]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_464_0, step_464_1, step_464_2, step_464_3, step_464_4, step_464_5]

theorem empty_464 : search 183 [112014] 8 18411 3 9 5 9 [0] = [] := by
  rw [shape_464]
  rw [leaf_465, leaf_466, leaf_467, empty_468]
  rfl
