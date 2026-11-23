import Conway.Z11Kernel
import Conway.Z11Kernel.L7492
import Conway.Z11Kernel.E7493
import Conway.Z11Kernel.L7517
import Conway.Z11Kernel.L7518

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7491 : rowOpen [2015584, 2124794] 6 11882 7 19 [7, 9] = true := by
  decide +kernel

theorem step_7491_0 : step 0 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = some (7, 11882, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_7491_1 : step 1 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = some (7, 58538, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_7491_2 : step 2 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = some (7, 105194, 5, 15, 5, [5, 3]) := by
  decide +kernel

theorem step_7491_3 : step 3 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = some (7, 151850, 4, 10, 5, [4, 0]) := by
  decide +kernel

theorem step_7491_4 : step 4 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = none := by
  decide +kernel

theorem step_7491_5 : step 5 [2015584, 2124794] 6 11882 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_7491 : search 177 [2015584, 2124794] 6 11882 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2124794] 7 11882 7 19 5 9 [7, 9] ++ search 176 [2015584, 2124794] 7 58538 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2124794] 7 105194 5 15 5 9 [5, 3]) ++ search 176 [2015584, 2124794] 7 151850 4 10 5 9 [4, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7491]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7491_0, step_7491_1, step_7491_2, step_7491_3, step_7491_4, step_7491_5]

theorem empty_7491 : search 177 [2015584, 2124794] 6 11882 7 19 5 9 [7, 9] = [] := by
  rw [shape_7491]
  rw [leaf_7492, empty_7493, leaf_7517, leaf_7518]
  rfl
