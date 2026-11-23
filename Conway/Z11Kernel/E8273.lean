import Conway.Z11Kernel
import Conway.Z11Kernel.L8274
import Conway.Z11Kernel.E8275
import Conway.Z11Kernel.L8293

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8273 : rowOpen [2015584, 2578394] 7 164810 4 10 [4, 6] = true := by
  decide +kernel

theorem step_8273_0 : step 0 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = some (8, 164810, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_8273_1 : step 1 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = some (8, 444746, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8273_2 : step 2 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = some (8, 724682, 2, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_8273_3 : step 3 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_8273_4 : step 4 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_8273_5 : step 5 [2015584, 2578394] 7 164810 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_8273 : search 176 [2015584, 2578394] 7 164810 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 2578394] 8 164810 4 10 5 9 [4, 6] ++ search 175 [2015584, 2578394] 8 444746 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2578394] 8 724682 2 6 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8273]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8273_0, step_8273_1, step_8273_2, step_8273_3, step_8273_4, step_8273_5]

theorem empty_8273 : search 176 [2015584, 2578394] 7 164810 4 10 5 9 [4, 6] = [] := by
  rw [shape_8273]
  rw [leaf_8274, empty_8275, leaf_8293]
  rfl
