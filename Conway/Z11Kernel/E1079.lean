import Conway.Z11Kernel
import Conway.Z11Kernel.L1080
import Conway.Z11Kernel.L1081
import Conway.Z11Kernel.L1082
import Conway.Z11Kernel.L1083
import Conway.Z11Kernel.L1084

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1079 : rowOpen [345264, 2342104] 3 74 10 24 [16, 14] = true := by
  decide +kernel

theorem step_1079_0 : step 0 [345264, 2342104] 3 74 10 24 5 [16, 14] = some (4, 74, 10, 24, 5, [16, 14]) := by
  decide +kernel

theorem step_1079_1 : step 1 [345264, 2342104] 3 74 10 24 5 [16, 14] = some (4, 290, 9, 23, 5, [14, 13]) := by
  decide +kernel

theorem step_1079_2 : step 2 [345264, 2342104] 3 74 10 24 5 [16, 14] = some (4, 506, 8, 20, 5, [12, 12]) := by
  decide +kernel

theorem step_1079_3 : step 3 [345264, 2342104] 3 74 10 24 5 [16, 14] = some (4, 722, 7, 15, 5, [10, 11]) := by
  decide +kernel

theorem step_1079_4 : step 4 [345264, 2342104] 3 74 10 24 5 [16, 14] = some (4, 938, 6, 8, 5, [8, 10]) := by
  decide +kernel

theorem step_1079_5 : step 5 [345264, 2342104] 3 74 10 24 5 [16, 14] = none := by
  decide +kernel

theorem shape_1079 : search 180 [345264, 2342104] 3 74 10 24 5 9 [16, 14] =
    (((((search 179 [345264, 2342104] 4 74 10 24 5 9 [16, 14] ++ search 179 [345264, 2342104] 4 290 9 23 5 9 [14, 13]) ++ search 179 [345264, 2342104] 4 506 8 20 5 9 [12, 12]) ++ search 179 [345264, 2342104] 4 722 7 15 5 9 [10, 11]) ++ search 179 [345264, 2342104] 4 938 6 8 5 9 [8, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1079]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1079_0, step_1079_1, step_1079_2, step_1079_3, step_1079_4, step_1079_5]

theorem empty_1079 : search 180 [345264, 2342104] 3 74 10 24 5 9 [16, 14] = [] := by
  rw [shape_1079]
  rw [leaf_1080, leaf_1081, leaf_1082, leaf_1083, leaf_1084]
  rfl
