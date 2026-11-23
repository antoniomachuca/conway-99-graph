import Conway.Z11Kernel
import Conway.Z11Kernel.L5781
import Conway.Z11Kernel.L5782
import Conway.Z11Kernel.L5783
import Conway.Z11Kernel.L5784
import Conway.Z11Kernel.E5785

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5780 : rowOpen [2015584, 4225394] 6 10802 7 21 [7, 7] = true := by
  decide +kernel

theorem step_5780_0 : step 0 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = some (7, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5780_1 : step 1 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = some (7, 57458, 6, 20, 5, [6, 7]) := by
  decide +kernel

theorem step_5780_2 : step 2 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = some (7, 104114, 5, 17, 5, [5, 7]) := by
  decide +kernel

theorem step_5780_3 : step 3 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = some (7, 150770, 4, 12, 5, [4, 7]) := by
  decide +kernel

theorem step_5780_4 : step 4 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = some (7, 197426, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5780_5 : step 5 [2015584, 4225394] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_5780 : search 177 [2015584, 4225394] 6 10802 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 4225394] 7 10802 7 21 5 9 [7, 7] ++ search 176 [2015584, 4225394] 7 57458 6 20 5 9 [6, 7]) ++ search 176 [2015584, 4225394] 7 104114 5 17 5 9 [5, 7]) ++ search 176 [2015584, 4225394] 7 150770 4 12 5 9 [4, 7]) ++ search 176 [2015584, 4225394] 7 197426 3 5 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5780]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5780_0, step_5780_1, step_5780_2, step_5780_3, step_5780_4, step_5780_5]

theorem empty_5780 : search 177 [2015584, 4225394] 6 10802 7 21 5 9 [7, 7] = [] := by
  rw [shape_5780]
  rw [leaf_5781, leaf_5782, leaf_5783, leaf_5784, empty_5785]
  rfl
