import Conway.Z11Kernel
import Conway.Z11Kernel.L8496
import Conway.Z11Kernel.E8497

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8495 : rowOpen [2015584] 6 27866 3 3 [3] = true := by
  decide +kernel

theorem step_8495_0 : step 0 [2015584] 6 27866 3 3 5 [3] = some (7, 27866, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_8495_1 : step 1 [2015584] 6 27866 3 3 5 [3] = some (7, 74522, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_8495_2 : step 2 [2015584] 6 27866 3 3 5 [3] = none := by
  decide +kernel

theorem step_8495_3 : step 3 [2015584] 6 27866 3 3 5 [3] = none := by
  decide +kernel

theorem step_8495_4 : step 4 [2015584] 6 27866 3 3 5 [3] = none := by
  decide +kernel

theorem step_8495_5 : step 5 [2015584] 6 27866 3 3 5 [3] = none := by
  decide +kernel

theorem shape_8495 : search 185 [2015584] 6 27866 3 3 5 9 [3] =
    (((((search 184 [2015584] 7 27866 3 3 5 9 [3] ++ search 184 [2015584] 7 74522 2 2 5 9 [2]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8495]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8495_0, step_8495_1, step_8495_2, step_8495_3, step_8495_4, step_8495_5]

theorem empty_8495 : search 185 [2015584] 6 27866 3 3 5 9 [3] = [] := by
  rw [shape_8495]
  rw [leaf_8496, empty_8497]
  rfl
