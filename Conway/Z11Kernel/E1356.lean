import Conway.Z11Kernel
import Conway.Z11Kernel.L1357
import Conway.Z11Kernel.L1358
import Conway.Z11Kernel.L1359
import Conway.Z11Kernel.L1360
import Conway.Z11Kernel.L1361
import Conway.Z11Kernel.L1362

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1356 : rowOpen [345264, 3461884] 4 224 10 28 [14, 10] = true := by
  decide +kernel

theorem step_1356_0 : step 0 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1356_1 : step 1 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 1520, 9, 27, 5, [12, 9]) := by
  decide +kernel

theorem step_1356_2 : step 2 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 2816, 8, 24, 5, [10, 8]) := by
  decide +kernel

theorem step_1356_3 : step 3 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 4112, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1356_4 : step 4 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 5408, 6, 12, 5, [6, 6]) := by
  decide +kernel

theorem step_1356_5 : step 5 [345264, 3461884] 4 224 10 28 5 [14, 10] = some (5, 6704, 5, 3, 5, [4, 5]) := by
  decide +kernel

theorem shape_1356 : search 179 [345264, 3461884] 4 224 10 28 5 9 [14, 10] =
    (((((search 178 [345264, 3461884] 5 224 10 28 5 9 [14, 10] ++ search 178 [345264, 3461884] 5 1520 9 27 5 9 [12, 9]) ++ search 178 [345264, 3461884] 5 2816 8 24 5 9 [10, 8]) ++ search 178 [345264, 3461884] 5 4112 7 19 5 9 [8, 7]) ++ search 178 [345264, 3461884] 5 5408 6 12 5 9 [6, 6]) ++ search 178 [345264, 3461884] 5 6704 5 3 5 9 [4, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1356]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1356_0, step_1356_1, step_1356_2, step_1356_3, step_1356_4, step_1356_5]

theorem empty_1356 : search 179 [345264, 3461884] 4 224 10 28 5 9 [14, 10] = [] := by
  rw [shape_1356]
  rw [leaf_1357, leaf_1358, leaf_1359, leaf_1360, leaf_1361, leaf_1362]
  rfl
