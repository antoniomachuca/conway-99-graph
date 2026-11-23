import Conway.Z11Kernel
import Conway.Z11Kernel.E1149
import Conway.Z11Kernel.E1226
import Conway.Z11Kernel.E1423
import Conway.Z11Kernel.L1478

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1148 : rowOpen [345264] 3 52 7 11 [8] = true := by
  decide +kernel

theorem step_1148_0 : step 0 [345264] 3 52 7 11 5 [8] = some (4, 52, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1148_1 : step 1 [345264] 3 52 7 11 5 [8] = some (4, 268, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1148_2 : step 2 [345264] 3 52 7 11 5 [8] = some (4, 484, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1148_3 : step 3 [345264] 3 52 7 11 5 [8] = some (4, 700, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_1148_4 : step 4 [345264] 3 52 7 11 5 [8] = none := by
  decide +kernel

theorem step_1148_5 : step 5 [345264] 3 52 7 11 5 [8] = none := by
  decide +kernel

theorem shape_1148 : search 188 [345264] 3 52 7 11 5 9 [8] =
    (((((search 187 [345264] 4 52 7 11 5 9 [8] ++ search 187 [345264] 4 268 6 10 5 9 [6]) ++ search 187 [345264] 4 484 5 7 5 9 [4]) ++ search 187 [345264] 4 700 4 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1148]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1148_0, step_1148_1, step_1148_2, step_1148_3, step_1148_4, step_1148_5]

theorem empty_1148 : search 188 [345264] 3 52 7 11 5 9 [8] = [] := by
  rw [shape_1148]
  rw [empty_1149, empty_1226, empty_1423, leaf_1478]
  rfl
