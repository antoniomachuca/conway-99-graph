import Conway.Z11Kernel
import Conway.Z11Kernel.L1174
import Conway.Z11Kernel.E1175
import Conway.Z11Kernel.L1196

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1173 : rowOpen [345264] 6 16900 4 6 [2] = true := by
  decide +kernel

theorem step_1173_0 : step 0 [345264] 6 16900 4 6 5 [2] = some (7, 16900, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1173_1 : step 1 [345264] 6 16900 4 6 5 [2] = some (7, 63556, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1173_2 : step 2 [345264] 6 16900 4 6 5 [2] = some (7, 110212, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1173_3 : step 3 [345264] 6 16900 4 6 5 [2] = none := by
  decide +kernel

theorem step_1173_4 : step 4 [345264] 6 16900 4 6 5 [2] = none := by
  decide +kernel

theorem step_1173_5 : step 5 [345264] 6 16900 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1173 : search 185 [345264] 6 16900 4 6 5 9 [2] =
    (((((search 184 [345264] 7 16900 4 6 5 9 [2] ++ search 184 [345264] 7 63556 3 5 5 9 [1]) ++ search 184 [345264] 7 110212 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1173]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1173_0, step_1173_1, step_1173_2, step_1173_3, step_1173_4, step_1173_5]

theorem empty_1173 : search 185 [345264] 6 16900 4 6 5 9 [2] = [] := by
  rw [shape_1173]
  rw [leaf_1174, empty_1175, leaf_1196]
  rfl
