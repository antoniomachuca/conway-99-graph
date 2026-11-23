import Conway.Z11Kernel
import Conway.Z11Kernel.L2673
import Conway.Z11Kernel.E2674

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2672 : rowOpen [2015584, 6027914] 6 27866 3 3 [3, 9] = true := by
  decide +kernel

theorem step_2672_0 : step 0 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = some (7, 27866, 3, 3, 5, [3, 9]) := by
  decide +kernel

theorem step_2672_1 : step 1 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = some (7, 74522, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_2672_2 : step 2 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = none := by
  decide +kernel

theorem step_2672_3 : step 3 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = none := by
  decide +kernel

theorem step_2672_4 : step 4 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = none := by
  decide +kernel

theorem step_2672_5 : step 5 [2015584, 6027914] 6 27866 3 3 5 [3, 9] = none := by
  decide +kernel

theorem shape_2672 : search 177 [2015584, 6027914] 6 27866 3 3 5 9 [3, 9] =
    (((((search 176 [2015584, 6027914] 7 27866 3 3 5 9 [3, 9] ++ search 176 [2015584, 6027914] 7 74522 2 2 5 9 [2, 6]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2672]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2672_0, step_2672_1, step_2672_2, step_2672_3, step_2672_4, step_2672_5]

theorem empty_2672 : search 177 [2015584, 6027914] 6 27866 3 3 5 9 [3, 9] = [] := by
  rw [shape_2672]
  rw [leaf_2673, empty_2674]
  rfl
