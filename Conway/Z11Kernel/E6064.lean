import Conway.Z11Kernel
import Conway.Z11Kernel.L6065
import Conway.Z11Kernel.L6066
import Conway.Z11Kernel.L6067
import Conway.Z11Kernel.E6068

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6064 : rowOpen [2015584, 2320274] 8 702866 3 9 [3, 3] = true := by
  decide +kernel

theorem step_6064_0 : step 0 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = some (9, 702866, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6064_1 : step 1 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = some (9, 2382482, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_6064_2 : step 2 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = some (9, 4062098, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_6064_3 : step 3 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = some (9, 5741714, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6064_4 : step 4 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_6064_5 : step 5 [2015584, 2320274] 8 702866 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_6064 : search 175 [2015584, 2320274] 8 702866 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2320274] 9 702866 3 9 5 9 [3, 3] ++ search 174 [2015584, 2320274] 9 2382482 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2320274] 9 4062098 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2320274] 9 5741714 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6064]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6064_0, step_6064_1, step_6064_2, step_6064_3, step_6064_4, step_6064_5]

theorem empty_6064 : search 175 [2015584, 2320274] 8 702866 3 9 5 9 [3, 3] = [] := by
  rw [shape_6064]
  rw [leaf_6065, leaf_6066, leaf_6067, empty_6068]
  rfl
