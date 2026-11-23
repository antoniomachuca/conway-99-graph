import Conway.Z11Kernel
import Conway.Z11Kernel.L3597
import Conway.Z11Kernel.L3598
import Conway.Z11Kernel.E3599
import Conway.Z11Kernel.L3613

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3596 : rowOpen [2015584, 2366714] 7 96554 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3596_0 : step 0 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = some (8, 96554, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3596_1 : step 1 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = some (8, 376490, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_3596_2 : step 2 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = some (8, 656426, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3596_3 : step 3 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = some (8, 936362, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_3596_4 : step 4 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3596_5 : step 5 [2015584, 2366714] 7 96554 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3596 : search 176 [2015584, 2366714] 7 96554 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2366714] 8 96554 5 13 5 9 [5, 7] ++ search 175 [2015584, 2366714] 8 376490 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2366714] 8 656426 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2366714] 8 936362 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3596]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3596_0, step_3596_1, step_3596_2, step_3596_3, step_3596_4, step_3596_5]

theorem empty_3596 : search 176 [2015584, 2366714] 7 96554 5 13 5 9 [5, 7] = [] := by
  rw [shape_3596]
  rw [leaf_3597, leaf_3598, empty_3599, leaf_3613]
  rfl
