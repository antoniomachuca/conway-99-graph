import Conway.Z11Kernel
import Conway.Z11Kernel.L6900
import Conway.Z11Kernel.L6901
import Conway.Z11Kernel.E6902
import Conway.Z11Kernel.L6911

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6899 : rowOpen [2015584, 2307314] 7 155954 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6899_0 : step 0 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = some (8, 155954, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6899_1 : step 1 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = some (8, 435890, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_6899_2 : step 2 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = some (8, 715826, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6899_3 : step 3 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = some (8, 995762, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_6899_4 : step 4 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6899_5 : step 5 [2015584, 2307314] 7 155954 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6899 : search 176 [2015584, 2307314] 7 155954 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2307314] 8 155954 5 13 5 9 [5, 7] ++ search 175 [2015584, 2307314] 8 435890 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2307314] 8 715826 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2307314] 8 995762 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6899]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6899_0, step_6899_1, step_6899_2, step_6899_3, step_6899_4, step_6899_5]

theorem empty_6899 : search 176 [2015584, 2307314] 7 155954 5 13 5 9 [5, 7] = [] := by
  rw [shape_6899]
  rw [leaf_6900, leaf_6901, empty_6902, leaf_6911]
  rfl
