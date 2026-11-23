import Conway.Z11Kernel
import Conway.Z11Kernel.L2675
import Conway.Z11Kernel.E2676

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2674 : rowOpen [2015584, 6027914] 7 74522 2 2 [2, 6] = true := by
  decide +kernel

theorem step_2674_0 : step 0 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = some (8, 74522, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_2674_1 : step 1 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = some (8, 354458, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_2674_2 : step 2 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2674_3 : step 3 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2674_4 : step 4 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_2674_5 : step 5 [2015584, 6027914] 7 74522 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_2674 : search 176 [2015584, 6027914] 7 74522 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 6027914] 8 74522 2 2 5 9 [2, 6] ++ search 175 [2015584, 6027914] 8 354458 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2674]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2674_0, step_2674_1, step_2674_2, step_2674_3, step_2674_4, step_2674_5]

theorem empty_2674 : search 176 [2015584, 6027914] 7 74522 2 2 5 9 [2, 6] = [] := by
  rw [shape_2674]
  rw [leaf_2675, empty_2676]
  rfl
