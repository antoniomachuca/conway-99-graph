import Conway.Z11Kernel
import Conway.Z11Kernel.L3547
import Conway.Z11Kernel.L3548
import Conway.Z11Kernel.E3549
import Conway.Z11Kernel.L3566
import Conway.Z11Kernel.L3567

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3546 : rowOpen [2015584, 3766394] 6 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3546_0 : step 0 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = some (7, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3546_1 : step 1 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = some (7, 49898, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_3546_2 : step 2 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = some (7, 96554, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3546_3 : step 3 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = some (7, 143210, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_3546_4 : step 4 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = some (7, 189866, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_3546_5 : step 5 [2015584, 3766394] 6 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3546 : search 177 [2015584, 3766394] 6 3242 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3766394] 7 3242 7 17 5 9 [7, 11] ++ search 176 [2015584, 3766394] 7 49898 6 16 5 9 [6, 9]) ++ search 176 [2015584, 3766394] 7 96554 5 13 5 9 [5, 7]) ++ search 176 [2015584, 3766394] 7 143210 4 8 5 9 [4, 5]) ++ search 176 [2015584, 3766394] 7 189866 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3546]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3546_0, step_3546_1, step_3546_2, step_3546_3, step_3546_4, step_3546_5]

theorem empty_3546 : search 177 [2015584, 3766394] 6 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3546]
  rw [leaf_3547, leaf_3548, empty_3549, leaf_3566, leaf_3567]
  rfl
