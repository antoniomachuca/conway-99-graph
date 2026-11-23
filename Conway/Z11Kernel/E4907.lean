import Conway.Z11Kernel
import Conway.Z11Kernel.L4908
import Conway.Z11Kernel.L4909
import Conway.Z11Kernel.E4910

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4907 : rowOpen [2015584, 3998594] 7 144290 4 8 [4, 8] = true := by
  decide +kernel

theorem step_4907_0 : step 0 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = some (8, 144290, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4907_1 : step 1 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = some (8, 424226, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_4907_2 : step 2 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = some (8, 704162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4907_3 : step 3 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4907_4 : step 4 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4907_5 : step 5 [2015584, 3998594] 7 144290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_4907 : search 176 [2015584, 3998594] 7 144290 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 3998594] 8 144290 4 8 5 9 [4, 8] ++ search 175 [2015584, 3998594] 8 424226 3 7 5 9 [3, 6]) ++ search 175 [2015584, 3998594] 8 704162 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4907]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4907_0, step_4907_1, step_4907_2, step_4907_3, step_4907_4, step_4907_5]

theorem empty_4907 : search 176 [2015584, 3998594] 7 144290 4 8 5 9 [4, 8] = [] := by
  rw [shape_4907]
  rw [leaf_4908, leaf_4909, empty_4910]
  rfl
