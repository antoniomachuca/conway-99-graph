import Conway.Z11Kernel
import Conway.Z11Kernel.E7992
import Conway.Z11Kernel.L8044
import Conway.Z11Kernel.E8045

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7991 : rowOpen [2015584] 6 26570 4 8 [4] = true := by
  decide +kernel

theorem step_7991_0 : step 0 [2015584] 6 26570 4 8 5 [4] = some (7, 26570, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7991_1 : step 1 [2015584] 6 26570 4 8 5 [4] = some (7, 73226, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_7991_2 : step 2 [2015584] 6 26570 4 8 5 [4] = some (7, 119882, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7991_3 : step 3 [2015584] 6 26570 4 8 5 [4] = none := by
  decide +kernel

theorem step_7991_4 : step 4 [2015584] 6 26570 4 8 5 [4] = none := by
  decide +kernel

theorem step_7991_5 : step 5 [2015584] 6 26570 4 8 5 [4] = none := by
  decide +kernel

theorem shape_7991 : search 185 [2015584] 6 26570 4 8 5 9 [4] =
    (((((search 184 [2015584] 7 26570 4 8 5 9 [4] ++ search 184 [2015584] 7 73226 3 7 5 9 [3]) ++ search 184 [2015584] 7 119882 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7991]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7991_0, step_7991_1, step_7991_2, step_7991_3, step_7991_4, step_7991_5]

theorem empty_7991 : search 185 [2015584] 6 26570 4 8 5 9 [4] = [] := by
  rw [shape_7991]
  rw [empty_7992, leaf_8044, empty_8045]
  rfl
