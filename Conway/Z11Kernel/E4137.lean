import Conway.Z11Kernel
import Conway.Z11Kernel.L4138
import Conway.Z11Kernel.L4139
import Conway.Z11Kernel.E4140
import Conway.Z11Kernel.L4163
import Conway.Z11Kernel.L4164

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4137 : rowOpen [2015584, 2353754] 5 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_4137_0 : step 0 [2015584, 2353754] 5 650 9 21 5 [9, 15] = some (6, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_4137_1 : step 1 [2015584, 2353754] 5 650 9 21 5 [9, 15] = some (6, 8426, 8, 20, 5, [8, 13]) := by
  decide +kernel

theorem step_4137_2 : step 2 [2015584, 2353754] 5 650 9 21 5 [9, 15] = some (6, 16202, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4137_3 : step 3 [2015584, 2353754] 5 650 9 21 5 [9, 15] = some (6, 23978, 6, 12, 5, [6, 9]) := by
  decide +kernel

theorem step_4137_4 : step 4 [2015584, 2353754] 5 650 9 21 5 [9, 15] = some (6, 31754, 5, 5, 5, [5, 7]) := by
  decide +kernel

theorem step_4137_5 : step 5 [2015584, 2353754] 5 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_4137 : search 178 [2015584, 2353754] 5 650 9 21 5 9 [9, 15] =
    (((((search 177 [2015584, 2353754] 6 650 9 21 5 9 [9, 15] ++ search 177 [2015584, 2353754] 6 8426 8 20 5 9 [8, 13]) ++ search 177 [2015584, 2353754] 6 16202 7 17 5 9 [7, 11]) ++ search 177 [2015584, 2353754] 6 23978 6 12 5 9 [6, 9]) ++ search 177 [2015584, 2353754] 6 31754 5 5 5 9 [5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4137]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4137_0, step_4137_1, step_4137_2, step_4137_3, step_4137_4, step_4137_5]

theorem empty_4137 : search 178 [2015584, 2353754] 5 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_4137]
  rw [leaf_4138, leaf_4139, empty_4140, leaf_4163, leaf_4164]
  rfl
