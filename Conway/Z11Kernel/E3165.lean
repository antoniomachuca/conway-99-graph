import Conway.Z11Kernel
import Conway.Z11Kernel.E3166
import Conway.Z11Kernel.L3182
import Conway.Z11Kernel.L3183

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3165 : rowOpen [2015584, 4116314] 6 26570 4 8 [4, 8] = true := by
  decide +kernel

theorem step_3165_0 : step 0 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = some (7, 26570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3165_1 : step 1 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = some (7, 73226, 3, 7, 5, [3, 4]) := by
  decide +kernel

theorem step_3165_2 : step 2 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = some (7, 119882, 2, 4, 5, [2, 0]) := by
  decide +kernel

theorem step_3165_3 : step 3 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3165_4 : step 4 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3165_5 : step 5 [2015584, 4116314] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_3165 : search 177 [2015584, 4116314] 6 26570 4 8 5 9 [4, 8] =
    (((((search 176 [2015584, 4116314] 7 26570 4 8 5 9 [4, 8] ++ search 176 [2015584, 4116314] 7 73226 3 7 5 9 [3, 4]) ++ search 176 [2015584, 4116314] 7 119882 2 4 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3165]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3165_0, step_3165_1, step_3165_2, step_3165_3, step_3165_4, step_3165_5]

theorem empty_3165 : search 177 [2015584, 4116314] 6 26570 4 8 5 9 [4, 8] = [] := by
  rw [shape_3165]
  rw [empty_3166, leaf_3182, leaf_3183]
  rfl
