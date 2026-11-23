import Conway.Z11Kernel
import Conway.Z11Kernel.L1236
import Conway.Z11Kernel.E1237

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1235 : rowOpen [345264] 8 661228 1 1 [0] = true := by
  decide +kernel

theorem step_1235_0 : step 0 [345264] 8 661228 1 1 5 [0] = some (9, 661228, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1235_1 : step 1 [345264] 8 661228 1 1 5 [0] = some (9, 2340844, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1235_2 : step 2 [345264] 8 661228 1 1 5 [0] = none := by
  decide +kernel

theorem step_1235_3 : step 3 [345264] 8 661228 1 1 5 [0] = none := by
  decide +kernel

theorem step_1235_4 : step 4 [345264] 8 661228 1 1 5 [0] = none := by
  decide +kernel

theorem step_1235_5 : step 5 [345264] 8 661228 1 1 5 [0] = none := by
  decide +kernel

theorem shape_1235 : search 183 [345264] 8 661228 1 1 5 9 [0] =
    (((((search 182 [345264] 9 661228 1 1 5 9 [0] ++ search 182 [345264] 9 2340844 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1235]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1235_0, step_1235_1, step_1235_2, step_1235_3, step_1235_4, step_1235_5]

theorem empty_1235 : search 183 [345264] 8 661228 1 1 5 9 [0] = [] := by
  rw [shape_1235]
  rw [leaf_1236, empty_1237]
  rfl
