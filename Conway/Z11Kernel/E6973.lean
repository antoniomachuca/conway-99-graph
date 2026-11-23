import Conway.Z11Kernel
import Conway.Z11Kernel.L6974
import Conway.Z11Kernel.L6975
import Conway.Z11Kernel.E6976
import Conway.Z11Kernel.E7075
import Conway.Z11Kernel.L7126

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6973 : rowOpen [2015584] 6 16202 7 17 [7] = true := by
  decide +kernel

theorem step_6973_0 : step 0 [2015584] 6 16202 7 17 5 [7] = some (7, 16202, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_6973_1 : step 1 [2015584] 6 16202 7 17 5 [7] = some (7, 62858, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_6973_2 : step 2 [2015584] 6 16202 7 17 5 [7] = some (7, 109514, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6973_3 : step 3 [2015584] 6 16202 7 17 5 [7] = some (7, 156170, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_6973_4 : step 4 [2015584] 6 16202 7 17 5 [7] = some (7, 202826, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_6973_5 : step 5 [2015584] 6 16202 7 17 5 [7] = none := by
  decide +kernel

theorem shape_6973 : search 185 [2015584] 6 16202 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 16202 7 17 5 9 [7] ++ search 184 [2015584] 7 62858 6 16 5 9 [6]) ++ search 184 [2015584] 7 109514 5 13 5 9 [5]) ++ search 184 [2015584] 7 156170 4 8 5 9 [4]) ++ search 184 [2015584] 7 202826 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6973]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6973_0, step_6973_1, step_6973_2, step_6973_3, step_6973_4, step_6973_5]

theorem empty_6973 : search 185 [2015584] 6 16202 7 17 5 9 [7] = [] := by
  rw [shape_6973]
  rw [leaf_6974, leaf_6975, empty_6976, empty_7075, leaf_7126]
  rfl
