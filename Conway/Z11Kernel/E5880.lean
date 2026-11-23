import Conway.Z11Kernel
import Conway.Z11Kernel.L5881
import Conway.Z11Kernel.E5882

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5880 : rowOpen [2015584, 959474] 7 104114 5 17 [5, 3] = true := by
  decide +kernel

theorem step_5880_0 : step 0 [2015584, 959474] 7 104114 5 17 5 [5, 3] = some (8, 104114, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5880_1 : step 1 [2015584, 959474] 7 104114 5 17 5 [5, 3] = some (8, 384050, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5880_2 : step 2 [2015584, 959474] 7 104114 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5880_3 : step 3 [2015584, 959474] 7 104114 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5880_4 : step 4 [2015584, 959474] 7 104114 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5880_5 : step 5 [2015584, 959474] 7 104114 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_5880 : search 176 [2015584, 959474] 7 104114 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 959474] 8 104114 5 17 5 9 [5, 3] ++ search 175 [2015584, 959474] 8 384050 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5880]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5880_0, step_5880_1, step_5880_2, step_5880_3, step_5880_4, step_5880_5]

theorem empty_5880 : search 176 [2015584, 959474] 7 104114 5 17 5 9 [5, 3] = [] := by
  rw [shape_5880]
  rw [leaf_5881, empty_5882]
  rfl
