import Conway.Z11Kernel
import Conway.Z11Kernel.L420
import Conway.Z11Kernel.L421
import Conway.Z11Kernel.L422
import Conway.Z11Kernel.E423

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_419 : rowOpen [112014] 8 109131 3 9 [0] = true := by
  decide +kernel

theorem step_419_0 : step 0 [112014] 8 109131 3 9 5 [0] = some (9, 109131, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_419_1 : step 1 [112014] 8 109131 3 9 5 [0] = some (9, 1788747, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_419_2 : step 2 [112014] 8 109131 3 9 5 [0] = some (9, 3468363, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_419_3 : step 3 [112014] 8 109131 3 9 5 [0] = some (9, 5147979, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_419_4 : step 4 [112014] 8 109131 3 9 5 [0] = none := by
  decide +kernel

theorem step_419_5 : step 5 [112014] 8 109131 3 9 5 [0] = none := by
  decide +kernel

theorem shape_419 : search 183 [112014] 8 109131 3 9 5 9 [0] =
    (((((search 182 [112014] 9 109131 3 9 5 9 [0] ++ search 182 [112014] 9 1788747 2 8 5 9 [0]) ++ search 182 [112014] 9 3468363 1 5 5 9 [0]) ++ search 182 [112014] 9 5147979 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_419]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_419_0, step_419_1, step_419_2, step_419_3, step_419_4, step_419_5]

theorem empty_419 : search 183 [112014] 8 109131 3 9 5 9 [0] = [] := by
  rw [shape_419]
  rw [leaf_420, leaf_421, leaf_422, empty_423]
  rfl
