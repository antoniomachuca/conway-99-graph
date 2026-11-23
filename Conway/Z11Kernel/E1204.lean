import Conway.Z11Kernel
import Conway.Z11Kernel.L1205
import Conway.Z11Kernel.L1206
import Conway.Z11Kernel.E1207

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1204 : rowOpen [345264] 8 337012 2 4 [0] = true := by
  decide +kernel

theorem step_1204_0 : step 0 [345264] 8 337012 2 4 5 [0] = some (9, 337012, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1204_1 : step 1 [345264] 8 337012 2 4 5 [0] = some (9, 2016628, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_1204_2 : step 2 [345264] 8 337012 2 4 5 [0] = some (9, 3696244, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1204_3 : step 3 [345264] 8 337012 2 4 5 [0] = none := by
  decide +kernel

theorem step_1204_4 : step 4 [345264] 8 337012 2 4 5 [0] = none := by
  decide +kernel

theorem step_1204_5 : step 5 [345264] 8 337012 2 4 5 [0] = none := by
  decide +kernel

theorem shape_1204 : search 183 [345264] 8 337012 2 4 5 9 [0] =
    (((((search 182 [345264] 9 337012 2 4 5 9 [0] ++ search 182 [345264] 9 2016628 1 3 5 9 [0]) ++ search 182 [345264] 9 3696244 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1204]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1204_0, step_1204_1, step_1204_2, step_1204_3, step_1204_4, step_1204_5]

theorem empty_1204 : search 183 [345264] 8 337012 2 4 5 9 [0] = [] := by
  rw [shape_1204]
  rw [leaf_1205, leaf_1206, empty_1207]
  rfl
