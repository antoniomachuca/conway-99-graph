import Conway.Z11Kernel
import Conway.Z11Kernel.L6403
import Conway.Z11Kernel.L6404
import Conway.Z11Kernel.L6405
import Conway.Z11Kernel.L6406
import Conway.Z11Kernel.E6407

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6402 : rowOpen [2015584, 5152034] 7 110594 5 17 [5, 3] = true := by
  decide +kernel

theorem step_6402_0 : step 0 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = some (8, 110594, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_6402_1 : step 1 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = some (8, 390530, 4, 16, 5, [4, 3]) := by
  decide +kernel

theorem step_6402_2 : step 2 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = some (8, 670466, 3, 13, 5, [3, 3]) := by
  decide +kernel

theorem step_6402_3 : step 3 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = some (8, 950402, 2, 8, 5, [2, 3]) := by
  decide +kernel

theorem step_6402_4 : step 4 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = some (8, 1230338, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_6402_5 : step 5 [2015584, 5152034] 7 110594 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_6402 : search 176 [2015584, 5152034] 7 110594 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 5152034] 8 110594 5 17 5 9 [5, 3] ++ search 175 [2015584, 5152034] 8 390530 4 16 5 9 [4, 3]) ++ search 175 [2015584, 5152034] 8 670466 3 13 5 9 [3, 3]) ++ search 175 [2015584, 5152034] 8 950402 2 8 5 9 [2, 3]) ++ search 175 [2015584, 5152034] 8 1230338 1 1 5 9 [1, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6402]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6402_0, step_6402_1, step_6402_2, step_6402_3, step_6402_4, step_6402_5]

theorem empty_6402 : search 176 [2015584, 5152034] 7 110594 5 17 5 9 [5, 3] = [] := by
  rw [shape_6402]
  rw [leaf_6403, leaf_6404, leaf_6405, leaf_6406, empty_6407]
  rfl
