import Conway.Z11Kernel
import Conway.Z11Kernel.L1063
import Conway.Z11Kernel.E1064
import Conway.Z11Kernel.E1128
import Conway.Z11Kernel.L1147

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1062 : rowOpen [345264] 3 16 8 12 [10] = true := by
  decide +kernel

theorem step_1062_0 : step 0 [345264] 3 16 8 12 5 [10] = some (4, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_1062_1 : step 1 [345264] 3 16 8 12 5 [10] = some (4, 232, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1062_2 : step 2 [345264] 3 16 8 12 5 [10] = some (4, 448, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1062_3 : step 3 [345264] 3 16 8 12 5 [10] = some (4, 664, 5, 3, 5, [4]) := by
  decide +kernel

theorem step_1062_4 : step 4 [345264] 3 16 8 12 5 [10] = none := by
  decide +kernel

theorem step_1062_5 : step 5 [345264] 3 16 8 12 5 [10] = none := by
  decide +kernel

theorem shape_1062 : search 188 [345264] 3 16 8 12 5 9 [10] =
    (((((search 187 [345264] 4 16 8 12 5 9 [10] ++ search 187 [345264] 4 232 7 11 5 9 [8]) ++ search 187 [345264] 4 448 6 8 5 9 [6]) ++ search 187 [345264] 4 664 5 3 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1062]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1062_0, step_1062_1, step_1062_2, step_1062_3, step_1062_4, step_1062_5]

theorem empty_1062 : search 188 [345264] 3 16 8 12 5 9 [10] = [] := by
  rw [shape_1062]
  rw [leaf_1063, empty_1064, empty_1128, leaf_1147]
  rfl
