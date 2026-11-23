import Conway.Z11Kernel
import Conway.Z11Kernel.E3986
import Conway.Z11Kernel.L4011
import Conway.Z11Kernel.L4012
import Conway.Z11Kernel.L4013

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3985 : rowOpen [2015584, 4025594] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3985_0 : step 0 [2015584, 4025594] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3985_1 : step 1 [2015584, 4025594] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 11]) := by
  decide +kernel

theorem step_3985_2 : step 2 [2015584, 4025594] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 7]) := by
  decide +kernel

theorem step_3985_3 : step 3 [2015584, 4025594] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 3]) := by
  decide +kernel

theorem step_3985_4 : step 4 [2015584, 4025594] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem step_3985_5 : step 5 [2015584, 4025594] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3985 : search 179 [2015584, 4025594] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 4025594] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 4025594] 5 1946 8 20 5 9 [8, 11]) ++ search 178 [2015584, 4025594] 5 3242 7 17 5 9 [7, 7]) ++ search 178 [2015584, 4025594] 5 4538 6 12 5 9 [6, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3985]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3985_0, step_3985_1, step_3985_2, step_3985_3, step_3985_4, step_3985_5]

theorem empty_3985 : search 179 [2015584, 4025594] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3985]
  rw [empty_3986, leaf_4011, leaf_4012, leaf_4013]
  rfl
