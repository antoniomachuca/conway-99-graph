import Conway.Z11Kernel
import Conway.Z11Kernel.L7720
import Conway.Z11Kernel.E7721

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7719 : rowOpen [2015584, 5617514] 8 764858 1 1 [1, 3] = true := by
  decide +kernel

theorem step_7719_0 : step 0 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = some (9, 764858, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7719_1 : step 1 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = some (9, 2444474, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7719_2 : step 2 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7719_3 : step 3 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7719_4 : step 4 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7719_5 : step 5 [2015584, 5617514] 8 764858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_7719 : search 175 [2015584, 5617514] 8 764858 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5617514] 9 764858 1 1 5 9 [1, 3] ++ search 174 [2015584, 5617514] 9 2444474 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7719]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7719_0, step_7719_1, step_7719_2, step_7719_3, step_7719_4, step_7719_5]

theorem empty_7719 : search 175 [2015584, 5617514] 8 764858 1 1 5 9 [1, 3] = [] := by
  rw [shape_7719]
  rw [leaf_7720, empty_7721]
  rfl
