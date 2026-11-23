import Conway.Z11Kernel
import Conway.Z11Kernel.L1330
import Conway.Z11Kernel.L1331
import Conway.Z11Kernel.L1332
import Conway.Z11Kernel.L1333
import Conway.Z11Kernel.L1334
import Conway.Z11Kernel.L1335

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1329 : rowOpen [345264, 3928444] 4 224 10 28 [14, 10] = true := by
  decide +kernel

theorem step_1329_0 : step 0 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1329_1 : step 1 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 1520, 9, 27, 5, [12, 9]) := by
  decide +kernel

theorem step_1329_2 : step 2 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 2816, 8, 24, 5, [10, 8]) := by
  decide +kernel

theorem step_1329_3 : step 3 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 4112, 7, 19, 5, [8, 7]) := by
  decide +kernel

theorem step_1329_4 : step 4 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 5408, 6, 12, 5, [6, 6]) := by
  decide +kernel

theorem step_1329_5 : step 5 [345264, 3928444] 4 224 10 28 5 [14, 10] = some (5, 6704, 5, 3, 5, [4, 5]) := by
  decide +kernel

theorem shape_1329 : search 179 [345264, 3928444] 4 224 10 28 5 9 [14, 10] =
    (((((search 178 [345264, 3928444] 5 224 10 28 5 9 [14, 10] ++ search 178 [345264, 3928444] 5 1520 9 27 5 9 [12, 9]) ++ search 178 [345264, 3928444] 5 2816 8 24 5 9 [10, 8]) ++ search 178 [345264, 3928444] 5 4112 7 19 5 9 [8, 7]) ++ search 178 [345264, 3928444] 5 5408 6 12 5 9 [6, 6]) ++ search 178 [345264, 3928444] 5 6704 5 3 5 9 [4, 5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1329]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1329_0, step_1329_1, step_1329_2, step_1329_3, step_1329_4, step_1329_5]

theorem empty_1329 : search 179 [345264, 3928444] 4 224 10 28 5 9 [14, 10] = [] := by
  rw [shape_1329]
  rw [leaf_1330, leaf_1331, leaf_1332, leaf_1333, leaf_1334, leaf_1335]
  rfl
