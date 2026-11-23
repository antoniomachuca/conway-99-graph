import Conway.Z11Kernel
import Conway.Z11Kernel.L1154
import Conway.Z11Kernel.L1155
import Conway.Z11Kernel.E1156
import Conway.Z11Kernel.L1172

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1153 : rowOpen [345264] 6 9124 5 9 [4] = true := by
  decide +kernel

theorem step_1153_0 : step 0 [345264] 6 9124 5 9 5 [4] = some (7, 9124, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_1153_1 : step 1 [345264] 6 9124 5 9 5 [4] = some (7, 55780, 4, 8, 5, [3]) := by
  decide +kernel

theorem step_1153_2 : step 2 [345264] 6 9124 5 9 5 [4] = some (7, 102436, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_1153_3 : step 3 [345264] 6 9124 5 9 5 [4] = some (7, 149092, 2, 0, 5, [1]) := by
  decide +kernel

theorem step_1153_4 : step 4 [345264] 6 9124 5 9 5 [4] = none := by
  decide +kernel

theorem step_1153_5 : step 5 [345264] 6 9124 5 9 5 [4] = none := by
  decide +kernel

theorem shape_1153 : search 185 [345264] 6 9124 5 9 5 9 [4] =
    (((((search 184 [345264] 7 9124 5 9 5 9 [4] ++ search 184 [345264] 7 55780 4 8 5 9 [3]) ++ search 184 [345264] 7 102436 3 5 5 9 [2]) ++ search 184 [345264] 7 149092 2 0 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1153]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1153_0, step_1153_1, step_1153_2, step_1153_3, step_1153_4, step_1153_5]

theorem empty_1153 : search 185 [345264] 6 9124 5 9 5 9 [4] = [] := by
  rw [shape_1153]
  rw [leaf_1154, leaf_1155, empty_1156, leaf_1172]
  rfl
