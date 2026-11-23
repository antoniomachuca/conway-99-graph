import Conway.Z11Kernel
import Conway.Z11Kernel.E5287
import Conway.Z11Kernel.E5318
import Conway.Z11Kernel.L5324

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5286 : rowOpen [2015584, 7102514] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_5286_0 : step 0 [2015584, 7102514] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_5286_1 : step 1 [2015584, 7102514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_5286_2 : step 2 [2015584, 7102514] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_5286_3 : step 3 [2015584, 7102514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_5286_4 : step 4 [2015584, 7102514] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_5286_5 : step 5 [2015584, 7102514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_5286 : search 181 [2015584, 7102514] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 7102514] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 7102514] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 7102514] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5286]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5286_0, step_5286_1, step_5286_2, step_5286_3, step_5286_4, step_5286_5]

theorem empty_5286 : search 181 [2015584, 7102514] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_5286]
  rw [empty_5287, empty_5318, leaf_5324]
  rfl
