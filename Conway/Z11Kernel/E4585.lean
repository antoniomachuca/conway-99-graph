import Conway.Z11Kernel
import Conway.Z11Kernel.L4586
import Conway.Z11Kernel.L4587
import Conway.Z11Kernel.E4588

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4585 : rowOpen [2015584, 4115234] 7 27650 4 8 [4, 8] = true := by
  decide +kernel

theorem step_4585_0 : step 0 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = some (8, 27650, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4585_1 : step 1 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = some (8, 307586, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_4585_2 : step 2 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = some (8, 587522, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4585_3 : step 3 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4585_4 : step 4 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4585_5 : step 5 [2015584, 4115234] 7 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_4585 : search 176 [2015584, 4115234] 7 27650 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4115234] 8 27650 4 8 5 9 [4, 8] ++ search 175 [2015584, 4115234] 8 307586 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4115234] 8 587522 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4585]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4585_0, step_4585_1, step_4585_2, step_4585_3, step_4585_4, step_4585_5]

theorem empty_4585 : search 176 [2015584, 4115234] 7 27650 4 8 5 9 [4, 8] = [] := by
  rw [shape_4585]
  rw [leaf_4586, leaf_4587, empty_4588]
  rfl
