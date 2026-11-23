import Conway.Z11Kernel
import Conway.Z11Kernel.L7267
import Conway.Z11Kernel.L7268
import Conway.Z11Kernel.L7269
import Conway.Z11Kernel.E7270

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7266 : rowOpen [2015584, 5468474] 7 74090 4 10 [4, 6] = true := by
  decide +kernel

theorem step_7266_0 : step 0 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = some (8, 74090, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7266_1 : step 1 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = some (8, 354026, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_7266_2 : step 2 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = some (8, 633962, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_7266_3 : step 3 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = some (8, 913898, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7266_4 : step 4 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7266_5 : step 5 [2015584, 5468474] 7 74090 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_7266 : search 176 [2015584, 5468474] 7 74090 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5468474] 8 74090 4 10 5 9 [4, 6] ++ search 175 [2015584, 5468474] 8 354026 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5468474] 8 633962 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5468474] 8 913898 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7266]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7266_0, step_7266_1, step_7266_2, step_7266_3, step_7266_4, step_7266_5]

theorem empty_7266 : search 176 [2015584, 5468474] 7 74090 4 10 5 9 [4, 6] = [] := by
  rw [shape_7266]
  rw [leaf_7267, leaf_7268, leaf_7269, empty_7270]
  rfl
