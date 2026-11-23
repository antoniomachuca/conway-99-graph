import Conway.Z11Kernel
import Conway.Z11Kernel.L1160
import Conway.Z11Kernel.E1161

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1159 : rowOpen [345264] 8 662308 1 1 [0] = true := by
  decide +kernel

theorem step_1159_0 : step 0 [345264] 8 662308 1 1 5 [0] = some (9, 662308, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1159_1 : step 1 [345264] 8 662308 1 1 5 [0] = some (9, 2341924, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1159_2 : step 2 [345264] 8 662308 1 1 5 [0] = none := by
  decide +kernel

theorem step_1159_3 : step 3 [345264] 8 662308 1 1 5 [0] = none := by
  decide +kernel

theorem step_1159_4 : step 4 [345264] 8 662308 1 1 5 [0] = none := by
  decide +kernel

theorem step_1159_5 : step 5 [345264] 8 662308 1 1 5 [0] = none := by
  decide +kernel

theorem shape_1159 : search 183 [345264] 8 662308 1 1 5 9 [0] =
    (((((search 182 [345264] 9 662308 1 1 5 9 [0] ++ search 182 [345264] 9 2341924 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1159]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1159_0, step_1159_1, step_1159_2, step_1159_3, step_1159_4, step_1159_5]

theorem empty_1159 : search 183 [345264] 8 662308 1 1 5 9 [0] = [] := by
  rw [shape_1159]
  rw [leaf_1160, empty_1161]
  rfl
