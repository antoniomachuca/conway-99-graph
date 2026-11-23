import Conway.Z11Kernel
import Conway.Z11Kernel.L8588
import Conway.Z11Kernel.L8589
import Conway.Z11Kernel.E8590

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8587 : rowOpen [2015584] 8 624242 2 4 [2] = true := by
  decide +kernel

theorem step_8587_0 : step 0 [2015584] 8 624242 2 4 5 [2] = some (9, 624242, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8587_1 : step 1 [2015584] 8 624242 2 4 5 [2] = some (9, 2303858, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8587_2 : step 2 [2015584] 8 624242 2 4 5 [2] = some (9, 3983474, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8587_3 : step 3 [2015584] 8 624242 2 4 5 [2] = none := by
  decide +kernel

theorem step_8587_4 : step 4 [2015584] 8 624242 2 4 5 [2] = none := by
  decide +kernel

theorem step_8587_5 : step 5 [2015584] 8 624242 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8587 : search 183 [2015584] 8 624242 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 624242 2 4 5 9 [2] ++ search 182 [2015584] 9 2303858 1 3 5 9 [1]) ++ search 182 [2015584] 9 3983474 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8587]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8587_0, step_8587_1, step_8587_2, step_8587_3, step_8587_4, step_8587_5]

theorem empty_8587 : search 183 [2015584] 8 624242 2 4 5 9 [2] = [] := by
  rw [shape_8587]
  rw [leaf_8588, leaf_8589, empty_8590]
  rfl
