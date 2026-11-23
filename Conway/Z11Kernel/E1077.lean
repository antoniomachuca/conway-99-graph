import Conway.Z11Kernel
import Conway.Z11Kernel.L1078
import Conway.Z11Kernel.E1079
import Conway.Z11Kernel.L1085

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1077 : rowOpen [345264, 2342104] 2 2 12 30 [20, 14] = true := by
  decide +kernel

theorem step_1077_0 : step 0 [345264, 2342104] 2 2 12 30 5 [20, 14] = some (3, 2, 12, 30, 5, [20, 14]) := by
  decide +kernel

theorem step_1077_1 : step 1 [345264, 2342104] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1077_2 : step 2 [345264, 2342104] 2 2 12 30 5 [20, 14] = some (3, 74, 10, 24, 5, [16, 14]) := by
  decide +kernel

theorem step_1077_3 : step 3 [345264, 2342104] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1077_4 : step 4 [345264, 2342104] 2 2 12 30 5 [20, 14] = some (3, 146, 8, 10, 5, [12, 14]) := by
  decide +kernel

theorem step_1077_5 : step 5 [345264, 2342104] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem shape_1077 : search 181 [345264, 2342104] 2 2 12 30 5 9 [20, 14] =
    (((((search 180 [345264, 2342104] 3 2 12 30 5 9 [20, 14] ++ []) ++ search 180 [345264, 2342104] 3 74 10 24 5 9 [16, 14]) ++ []) ++ search 180 [345264, 2342104] 3 146 8 10 5 9 [12, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1077]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1077_0, step_1077_1, step_1077_2, step_1077_3, step_1077_4, step_1077_5]

theorem empty_1077 : search 181 [345264, 2342104] 2 2 12 30 5 9 [20, 14] = [] := by
  rw [shape_1077]
  rw [leaf_1078, empty_1079, leaf_1085]
  rfl
