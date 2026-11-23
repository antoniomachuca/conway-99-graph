import Conway.Z11Kernel
import Conway.Z11Kernel.L1096
import Conway.Z11Kernel.E1097
import Conway.Z11Kernel.L1103

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1095 : rowOpen [345264, 3702904] 2 2 12 30 [20, 14] = true := by
  decide +kernel

theorem step_1095_0 : step 0 [345264, 3702904] 2 2 12 30 5 [20, 14] = some (3, 2, 12, 30, 5, [20, 14]) := by
  decide +kernel

theorem step_1095_1 : step 1 [345264, 3702904] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1095_2 : step 2 [345264, 3702904] 2 2 12 30 5 [20, 14] = some (3, 74, 10, 24, 5, [16, 14]) := by
  decide +kernel

theorem step_1095_3 : step 3 [345264, 3702904] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1095_4 : step 4 [345264, 3702904] 2 2 12 30 5 [20, 14] = some (3, 146, 8, 10, 5, [12, 14]) := by
  decide +kernel

theorem step_1095_5 : step 5 [345264, 3702904] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem shape_1095 : search 181 [345264, 3702904] 2 2 12 30 5 9 [20, 14] =
    (((((search 180 [345264, 3702904] 3 2 12 30 5 9 [20, 14] ++ []) ++ search 180 [345264, 3702904] 3 74 10 24 5 9 [16, 14]) ++ []) ++ search 180 [345264, 3702904] 3 146 8 10 5 9 [12, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1095]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1095_0, step_1095_1, step_1095_2, step_1095_3, step_1095_4, step_1095_5]

theorem empty_1095 : search 181 [345264, 3702904] 2 2 12 30 5 9 [20, 14] = [] := by
  rw [shape_1095]
  rw [leaf_1096, empty_1097, leaf_1103]
  rfl
