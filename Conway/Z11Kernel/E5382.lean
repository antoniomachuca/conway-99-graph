import Conway.Z11Kernel
import Conway.Z11Kernel.E5383
import Conway.Z11Kernel.L5401

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5382 : rowOpen [2015584, 3836594] 6 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5382_0 : step 0 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = some (7, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5382_1 : step 1 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = some (7, 73010, 4, 12, 5, [4, 3]) := by
  decide +kernel

theorem step_5382_2 : step 2 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5382_3 : step 3 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5382_4 : step 4 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5382_5 : step 5 [2015584, 3836594] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5382 : search 177 [2015584, 3836594] 6 26354 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 3836594] 7 26354 5 13 5 9 [5, 7] ++ search 176 [2015584, 3836594] 7 73010 4 12 5 9 [4, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5382]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5382_0, step_5382_1, step_5382_2, step_5382_3, step_5382_4, step_5382_5]

theorem empty_5382 : search 177 [2015584, 3836594] 6 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5382]
  rw [empty_5383, leaf_5401]
  rfl
