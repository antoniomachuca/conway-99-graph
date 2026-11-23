import Conway.Z11Kernel
import Conway.Z11Kernel.L1305
import Conway.Z11Kernel.L1306
import Conway.Z11Kernel.L1307
import Conway.Z11Kernel.L1308
import Conway.Z11Kernel.L1309
import Conway.Z11Kernel.L1310

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1304 : rowOpen [345264, 2334364] 4 224 10 28 [14, 10] = true := by
  decide +kernel

theorem step_1304_0 : step 0 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1304_1 : step 1 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 1520, 9, 27, 5, [12, 9]) := by
  decide +kernel

theorem step_1304_2 : step 2 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 2816, 8, 24, 5, [10, 8]) := by
  decide +kernel

theorem step_1304_3 : step 3 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 4112, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1304_4 : step 4 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 5408, 6, 12, 5, [6, 6]) := by
  decide +kernel

theorem step_1304_5 : step 5 [345264, 2334364] 4 224 10 28 5 [14, 10] = some (5, 6704, 5, 3, 5, [4, 5]) := by
  decide +kernel

theorem shape_1304 : search 179 [345264, 2334364] 4 224 10 28 5 9 [14, 10] =
    (((((search 178 [345264, 2334364] 5 224 10 28 5 9 [14, 10] ++ search 178 [345264, 2334364] 5 1520 9 27 5 9 [12, 9]) ++ search 178 [345264, 2334364] 5 2816 8 24 5 9 [10, 8]) ++ search 178 [345264, 2334364] 5 4112 7 19 5 9 [8, 7]) ++ search 178 [345264, 2334364] 5 5408 6 12 5 9 [6, 6]) ++ search 178 [345264, 2334364] 5 6704 5 3 5 9 [4, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1304]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1304_0, step_1304_1, step_1304_2, step_1304_3, step_1304_4, step_1304_5]

theorem empty_1304 : search 179 [345264, 2334364] 4 224 10 28 5 9 [14, 10] = [] := by
  rw [shape_1304]
  rw [leaf_1305, leaf_1306, leaf_1307, leaf_1308, leaf_1309, leaf_1310]
  rfl
