import Conway.Z11Kernel
import Conway.Z11Kernel.L7533
import Conway.Z11Kernel.L7534
import Conway.Z11Kernel.E7535
import Conway.Z11Kernel.E7638
import Conway.Z11Kernel.L7691

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7532 : rowOpen [2015584] 6 3242 7 17 [7] = true := by
  decide +kernel

theorem step_7532_0 : step 0 [2015584] 6 3242 7 17 5 [7] = some (7, 3242, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_7532_1 : step 1 [2015584] 6 3242 7 17 5 [7] = some (7, 49898, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_7532_2 : step 2 [2015584] 6 3242 7 17 5 [7] = some (7, 96554, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_7532_3 : step 3 [2015584] 6 3242 7 17 5 [7] = some (7, 143210, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7532_4 : step 4 [2015584] 6 3242 7 17 5 [7] = some (7, 189866, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_7532_5 : step 5 [2015584] 6 3242 7 17 5 [7] = none := by
  decide +kernel

theorem shape_7532 : search 185 [2015584] 6 3242 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 3242 7 17 5 9 [7] ++ search 184 [2015584] 7 49898 6 16 5 9 [6]) ++ search 184 [2015584] 7 96554 5 13 5 9 [5]) ++ search 184 [2015584] 7 143210 4 8 5 9 [4]) ++ search 184 [2015584] 7 189866 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7532]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7532_0, step_7532_1, step_7532_2, step_7532_3, step_7532_4, step_7532_5]

theorem empty_7532 : search 185 [2015584] 6 3242 7 17 5 9 [7] = [] := by
  rw [shape_7532]
  rw [leaf_7533, leaf_7534, empty_7535, empty_7638, leaf_7691]
  rfl
