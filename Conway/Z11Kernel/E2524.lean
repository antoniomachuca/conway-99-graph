import Conway.Z11Kernel
import Conway.Z11Kernel.E2525
import Conway.Z11Kernel.E2532
import Conway.Z11Kernel.L2538

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2524 : rowOpen [2015584, 4084994] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2524_0 : step 0 [2015584, 4084994] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2524_1 : step 1 [2015584, 4084994] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_2524_2 : step 2 [2015584, 4084994] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2524_3 : step 3 [2015584, 4084994] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_2524_4 : step 4 [2015584, 4084994] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_2524_5 : step 5 [2015584, 4084994] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_2524 : search 181 [2015584, 4084994] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 4084994] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 4084994] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 4084994] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2524]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2524_0, step_2524_1, step_2524_2, step_2524_3, step_2524_4, step_2524_5]

theorem empty_2524 : search 181 [2015584, 4084994] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2524]
  rw [empty_2525, empty_2532, leaf_2538]
  rfl
