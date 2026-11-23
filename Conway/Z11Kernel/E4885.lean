import Conway.Z11Kernel
import Conway.Z11Kernel.L4886
import Conway.Z11Kernel.E4887
import Conway.Z11Kernel.E4939
import Conway.Z11Kernel.L5030

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4885 : rowOpen [2015584] 6 32834 5 9 [5] = true := by
  decide +kernel

theorem step_4885_0 : step 0 [2015584] 6 32834 5 9 5 [5] = some (7, 32834, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_4885_1 : step 1 [2015584] 6 32834 5 9 5 [5] = some (7, 79490, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4885_2 : step 2 [2015584] 6 32834 5 9 5 [5] = some (7, 126146, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_4885_3 : step 3 [2015584] 6 32834 5 9 5 [5] = some (7, 172802, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_4885_4 : step 4 [2015584] 6 32834 5 9 5 [5] = none := by
  decide +kernel

theorem step_4885_5 : step 5 [2015584] 6 32834 5 9 5 [5] = none := by
  decide +kernel

theorem shape_4885 : search 185 [2015584] 6 32834 5 9 5 9 [5] =
    (((((search 184 [2015584] 7 32834 5 9 5 9 [5] ++ search 184 [2015584] 7 79490 4 8 5 9 [4]) ++ search 184 [2015584] 7 126146 3 5 5 9 [3]) ++ search 184 [2015584] 7 172802 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4885]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4885_0, step_4885_1, step_4885_2, step_4885_3, step_4885_4, step_4885_5]

theorem empty_4885 : search 185 [2015584] 6 32834 5 9 5 9 [5] = [] := by
  rw [shape_4885]
  rw [leaf_4886, empty_4887, empty_4939, leaf_5030]
  rfl
