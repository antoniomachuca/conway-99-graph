import Conway.Z11Kernel
import Conway.Z11Kernel.L6851
import Conway.Z11Kernel.L6852
import Conway.Z11Kernel.L6853
import Conway.Z11Kernel.E6854

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6850 : rowOpen [2015584, 3706994] 7 155954 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6850_0 : step 0 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = some (8, 155954, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6850_1 : step 1 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = some (8, 435890, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_6850_2 : step 2 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = some (8, 715826, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_6850_3 : step 3 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = some (8, 995762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6850_4 : step 4 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6850_5 : step 5 [2015584, 3706994] 7 155954 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6850 : search 176 [2015584, 3706994] 7 155954 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3706994] 8 155954 5 13 5 9 [5, 7] ++ search 175 [2015584, 3706994] 8 435890 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3706994] 8 715826 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3706994] 8 995762 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6850]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6850_0, step_6850_1, step_6850_2, step_6850_3, step_6850_4, step_6850_5]

theorem empty_6850 : search 176 [2015584, 3706994] 7 155954 5 13 5 9 [5, 7] = [] := by
  rw [shape_6850]
  rw [leaf_6851, leaf_6852, leaf_6853, empty_6854]
  rfl
