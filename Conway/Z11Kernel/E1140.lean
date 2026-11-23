import Conway.Z11Kernel
import Conway.Z11Kernel.L1141
import Conway.Z11Kernel.L1142
import Conway.Z11Kernel.L1143

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1140 : rowOpen [345264, 3695344] 2 2 12 30 [20, 14] = true := by
  decide +kernel

theorem step_1140_0 : step 0 [345264, 3695344] 2 2 12 30 5 [20, 14] = some (3, 2, 12, 30, 5, [20, 14]) := by
  decide +kernel

theorem step_1140_1 : step 1 [345264, 3695344] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1140_2 : step 2 [345264, 3695344] 2 2 12 30 5 [20, 14] = some (3, 74, 10, 24, 5, [16, 14]) := by
  decide +kernel

theorem step_1140_3 : step 3 [345264, 3695344] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem step_1140_4 : step 4 [345264, 3695344] 2 2 12 30 5 [20, 14] = some (3, 146, 8, 10, 5, [12, 14]) := by
  decide +kernel

theorem step_1140_5 : step 5 [345264, 3695344] 2 2 12 30 5 [20, 14] = none := by
  decide +kernel

theorem shape_1140 : search 181 [345264, 3695344] 2 2 12 30 5 9 [20, 14] =
    (((((search 180 [345264, 3695344] 3 2 12 30 5 9 [20, 14] ++ []) ++ search 180 [345264, 3695344] 3 74 10 24 5 9 [16, 14]) ++ []) ++ search 180 [345264, 3695344] 3 146 8 10 5 9 [12, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1140]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1140_0, step_1140_1, step_1140_2, step_1140_3, step_1140_4, step_1140_5]

theorem empty_1140 : search 181 [345264, 3695344] 2 2 12 30 5 9 [20, 14] = [] := by
  rw [shape_1140]
  rw [leaf_1141, leaf_1142, leaf_1143]
  rfl
