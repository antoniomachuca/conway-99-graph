import Conway.Z11Kernel
import Conway.Z11Kernel.L3971
import Conway.Z11Kernel.L3972
import Conway.Z11Kernel.E3973
import Conway.Z11Kernel.L4023

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3970 : rowOpen [2015584] 6 13178 6 12 [6] = true := by
  decide +kernel

theorem step_3970_0 : step 0 [2015584] 6 13178 6 12 5 [6] = some (7, 13178, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_3970_1 : step 1 [2015584] 6 13178 6 12 5 [6] = some (7, 59834, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_3970_2 : step 2 [2015584] 6 13178 6 12 5 [6] = some (7, 106490, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_3970_3 : step 3 [2015584] 6 13178 6 12 5 [6] = some (7, 153146, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_3970_4 : step 4 [2015584] 6 13178 6 12 5 [6] = none := by
  decide +kernel

theorem step_3970_5 : step 5 [2015584] 6 13178 6 12 5 [6] = none := by
  decide +kernel

theorem shape_3970 : search 185 [2015584] 6 13178 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 13178 6 12 5 9 [6] ++ search 184 [2015584] 7 59834 5 11 5 9 [5]) ++ search 184 [2015584] 7 106490 4 8 5 9 [4]) ++ search 184 [2015584] 7 153146 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3970]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3970_0, step_3970_1, step_3970_2, step_3970_3, step_3970_4, step_3970_5]

theorem empty_3970 : search 185 [2015584] 6 13178 6 12 5 9 [6] = [] := by
  rw [shape_3970]
  rw [leaf_3971, leaf_3972, empty_3973, leaf_4023]
  rfl
