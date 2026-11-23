import Conway.Z11Kernel
import Conway.Z11Kernel.L5842
import Conway.Z11Kernel.E5843

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5841 : rowOpen [2015584, 5158514] 8 1223858 1 1 [1, 3] = true := by
  decide +kernel

theorem step_5841_0 : step 0 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = some (9, 1223858, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5841_1 : step 1 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = some (9, 2903474, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5841_2 : step 2 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5841_3 : step 3 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5841_4 : step 4 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5841_5 : step 5 [2015584, 5158514] 8 1223858 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_5841 : search 175 [2015584, 5158514] 8 1223858 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5158514] 9 1223858 1 1 5 9 [1, 3] ++ search 174 [2015584, 5158514] 9 2903474 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5841]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5841_0, step_5841_1, step_5841_2, step_5841_3, step_5841_4, step_5841_5]

theorem empty_5841 : search 175 [2015584, 5158514] 8 1223858 1 1 5 9 [1, 3] = [] := by
  rw [shape_5841]
  rw [leaf_5842, empty_5843]
  rfl
