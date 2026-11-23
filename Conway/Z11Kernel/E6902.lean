import Conway.Z11Kernel
import Conway.Z11Kernel.L6903
import Conway.Z11Kernel.L6904
import Conway.Z11Kernel.L6905
import Conway.Z11Kernel.E6906

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6902 : rowOpen [2015584, 2307314] 8 715826 3 9 [3, 3] = true := by
  decide +kernel

theorem step_6902_0 : step 0 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = some (9, 715826, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6902_1 : step 1 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = some (9, 2395442, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_6902_2 : step 2 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = some (9, 4075058, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_6902_3 : step 3 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = some (9, 5754674, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6902_4 : step 4 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_6902_5 : step 5 [2015584, 2307314] 8 715826 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_6902 : search 175 [2015584, 2307314] 8 715826 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2307314] 9 715826 3 9 5 9 [3, 3] ++ search 174 [2015584, 2307314] 9 2395442 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2307314] 9 4075058 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2307314] 9 5754674 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6902]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6902_0, step_6902_1, step_6902_2, step_6902_3, step_6902_4, step_6902_5]

theorem empty_6902 : search 175 [2015584, 2307314] 8 715826 3 9 5 9 [3, 3] = [] := by
  rw [shape_6902]
  rw [leaf_6903, leaf_6904, leaf_6905, empty_6906]
  rfl
