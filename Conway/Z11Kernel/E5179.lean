import Conway.Z11Kernel
import Conway.Z11Kernel.L5180
import Conway.Z11Kernel.E5181
import Conway.Z11Kernel.E5278
import Conway.Z11Kernel.L5364
import Conway.Z11Kernel.E5365

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5179 : rowOpen [2015584] 6 10802 7 21 [7] = true := by
  decide +kernel

theorem step_5179_0 : step 0 [2015584] 6 10802 7 21 5 [7] = some (7, 10802, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_5179_1 : step 1 [2015584] 6 10802 7 21 5 [7] = some (7, 57458, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_5179_2 : step 2 [2015584] 6 10802 7 21 5 [7] = some (7, 104114, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5179_3 : step 3 [2015584] 6 10802 7 21 5 [7] = some (7, 150770, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_5179_4 : step 4 [2015584] 6 10802 7 21 5 [7] = some (7, 197426, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_5179_5 : step 5 [2015584] 6 10802 7 21 5 [7] = none := by
  decide +kernel

theorem shape_5179 : search 185 [2015584] 6 10802 7 21 5 9 [7] =
    (((((search 184 [2015584] 7 10802 7 21 5 9 [7] ++ search 184 [2015584] 7 57458 6 20 5 9 [6]) ++ search 184 [2015584] 7 104114 5 17 5 9 [5]) ++ search 184 [2015584] 7 150770 4 12 5 9 [4]) ++ search 184 [2015584] 7 197426 3 5 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5179]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5179_0, step_5179_1, step_5179_2, step_5179_3, step_5179_4, step_5179_5]

theorem empty_5179 : search 185 [2015584] 6 10802 7 21 5 9 [7] = [] := by
  rw [shape_5179]
  rw [leaf_5180, empty_5181, empty_5278, leaf_5364, empty_5365]
  rfl
