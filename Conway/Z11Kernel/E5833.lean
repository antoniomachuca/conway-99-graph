import Conway.Z11Kernel
import Conway.Z11Kernel.L5834
import Conway.Z11Kernel.L5835
import Conway.Z11Kernel.E5836
import Conway.Z11Kernel.L5848

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5833 : rowOpen [2015584, 5158514] 6 10802 7 21 [7, 7] = true := by
  decide +kernel

theorem step_5833_0 : step 0 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = some (7, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5833_1 : step 1 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = some (7, 57458, 6, 20, 5, [6, 5]) := by
  decide +kernel

theorem step_5833_2 : step 2 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = some (7, 104114, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5833_3 : step 3 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = some (7, 150770, 4, 12, 5, [4, 1]) := by
  decide +kernel

theorem step_5833_4 : step 4 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem step_5833_5 : step 5 [2015584, 5158514] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_5833 : search 177 [2015584, 5158514] 6 10802 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 5158514] 7 10802 7 21 5 9 [7, 7] ++ search 176 [2015584, 5158514] 7 57458 6 20 5 9 [6, 5]) ++ search 176 [2015584, 5158514] 7 104114 5 17 5 9 [5, 3]) ++ search 176 [2015584, 5158514] 7 150770 4 12 5 9 [4, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5833]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5833_0, step_5833_1, step_5833_2, step_5833_3, step_5833_4, step_5833_5]

theorem empty_5833 : search 177 [2015584, 5158514] 6 10802 7 21 5 9 [7, 7] = [] := by
  rw [shape_5833]
  rw [leaf_5834, leaf_5835, empty_5836, leaf_5848]
  rfl
