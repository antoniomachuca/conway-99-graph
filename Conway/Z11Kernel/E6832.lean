import Conway.Z11Kernel
import Conway.Z11Kernel.L6833
import Conway.Z11Kernel.E6834
import Conway.Z11Kernel.E6884

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6832 : rowOpen [2015584] 7 67826 3 5 [3] = true := by
  decide +kernel

theorem step_6832_0 : step 0 [2015584] 7 67826 3 5 5 [3] = some (8, 67826, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_6832_1 : step 1 [2015584] 7 67826 3 5 5 [3] = some (8, 347762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6832_2 : step 2 [2015584] 7 67826 3 5 5 [3] = some (8, 627698, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6832_3 : step 3 [2015584] 7 67826 3 5 5 [3] = none := by
  decide +kernel

theorem step_6832_4 : step 4 [2015584] 7 67826 3 5 5 [3] = none := by
  decide +kernel

theorem step_6832_5 : step 5 [2015584] 7 67826 3 5 5 [3] = none := by
  decide +kernel

theorem shape_6832 : search 184 [2015584] 7 67826 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 67826 3 5 5 9 [3] ++ search 183 [2015584] 8 347762 2 4 5 9 [2]) ++ search 183 [2015584] 8 627698 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6832]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6832_0, step_6832_1, step_6832_2, step_6832_3, step_6832_4, step_6832_5]

theorem empty_6832 : search 184 [2015584] 7 67826 3 5 5 9 [3] = [] := by
  rw [shape_6832]
  rw [leaf_6833, empty_6834, empty_6884]
  rfl
