import Conway.Z11Kernel
import Conway.Z11Kernel.L8548
import Conway.Z11Kernel.E8549
import Conway.Z11Kernel.E8651
import Conway.Z11Kernel.L8776

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8547 : rowOpen [2015584] 4 866 8 14 [8] = true := by
  decide +kernel

theorem step_8547_0 : step 0 [2015584] 4 866 8 14 5 [8] = some (5, 866, 8, 14, 5, [8]) := by
  decide +kernel

theorem step_8547_1 : step 1 [2015584] 4 866 8 14 5 [8] = some (5, 2162, 7, 13, 5, [7]) := by
  decide +kernel

theorem step_8547_2 : step 2 [2015584] 4 866 8 14 5 [8] = some (5, 3458, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_8547_3 : step 3 [2015584] 4 866 8 14 5 [8] = some (5, 4754, 5, 5, 5, [5]) := by
  decide +kernel

theorem step_8547_4 : step 4 [2015584] 4 866 8 14 5 [8] = none := by
  decide +kernel

theorem step_8547_5 : step 5 [2015584] 4 866 8 14 5 [8] = none := by
  decide +kernel

theorem shape_8547 : search 187 [2015584] 4 866 8 14 5 9 [8] =
    (((((search 186 [2015584] 5 866 8 14 5 9 [8] ++ search 186 [2015584] 5 2162 7 13 5 9 [7]) ++ search 186 [2015584] 5 3458 6 10 5 9 [6]) ++ search 186 [2015584] 5 4754 5 5 5 9 [5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8547]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8547_0, step_8547_1, step_8547_2, step_8547_3, step_8547_4, step_8547_5]

theorem empty_8547 : search 187 [2015584] 4 866 8 14 5 9 [8] = [] := by
  rw [shape_8547]
  rw [leaf_8548, empty_8549, empty_8651, leaf_8776]
  rfl
