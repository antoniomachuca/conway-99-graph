import Conway.Z11Kernel
import Conway.Z11Kernel.L1242
import Conway.Z11Kernel.L1243
import Conway.Z11Kernel.L1244
import Conway.Z11Kernel.L1245
import Conway.Z11Kernel.L1246
import Conway.Z11Kernel.L1247

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1241 : rowOpen [345264, 2340844] 4 224 10 28 [14, 10] = true := by
  decide +kernel

theorem step_1241_0 : step 0 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 224, 10, 28, 5, [14, 10]) := by
  decide +kernel

theorem step_1241_1 : step 1 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 1520, 9, 27, 5, [12, 10]) := by
  decide +kernel

theorem step_1241_2 : step 2 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 2816, 8, 24, 5, [10, 10]) := by
  decide +kernel

theorem step_1241_3 : step 3 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 4112, 7, 19, 5, [8, 10]) := by
  decide +kernel

theorem step_1241_4 : step 4 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 5408, 6, 12, 5, [6, 10]) := by
  decide +kernel

theorem step_1241_5 : step 5 [345264, 2340844] 4 224 10 28 5 [14, 10] = some (5, 6704, 5, 3, 5, [4, 10]) := by
  decide +kernel

theorem shape_1241 : search 179 [345264, 2340844] 4 224 10 28 5 9 [14, 10] =
    (((((search 178 [345264, 2340844] 5 224 10 28 5 9 [14, 10] ++ search 178 [345264, 2340844] 5 1520 9 27 5 9 [12, 10]) ++ search 178 [345264, 2340844] 5 2816 8 24 5 9 [10, 10]) ++ search 178 [345264, 2340844] 5 4112 7 19 5 9 [8, 10]) ++ search 178 [345264, 2340844] 5 5408 6 12 5 9 [6, 10]) ++ search 178 [345264, 2340844] 5 6704 5 3 5 9 [4, 10]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1241]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1241_0, step_1241_1, step_1241_2, step_1241_3, step_1241_4, step_1241_5]

theorem empty_1241 : search 179 [345264, 2340844] 4 224 10 28 5 9 [14, 10] = [] := by
  rw [shape_1241]
  rw [leaf_1242, leaf_1243, leaf_1244, leaf_1245, leaf_1246, leaf_1247]
  rfl
