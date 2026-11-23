import Conway.Z11Kernel
import Conway.Z11Kernel.E3363

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3362 : rowOpen [2015584, 2911034] 7 112106 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3362_0 : step 0 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = some (8, 112106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3362_1 : step 1 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3362_2 : step 2 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3362_3 : step 3 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3362_4 : step 4 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3362_5 : step 5 [2015584, 2911034] 7 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3362 : search 176 [2015584, 2911034] 7 112106 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 2911034] 8 112106 3 9 5 9 [3, 3] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3362]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3362_0, step_3362_1, step_3362_2, step_3362_3, step_3362_4, step_3362_5]

theorem empty_3362 : search 176 [2015584, 2911034] 7 112106 3 9 5 9 [3, 3] = [] := by
  rw [shape_3362]
  rw [empty_3363]
  rfl
