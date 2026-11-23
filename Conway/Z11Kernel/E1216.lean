import Conway.Z11Kernel
import Conway.Z11Kernel.L1217
import Conway.Z11Kernel.L1218
import Conway.Z11Kernel.L1219
import Conway.Z11Kernel.L1220
import Conway.Z11Kernel.L1221

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1216 : rowOpen [345264, 3696244] 3 80 9 23 [12, 9] = true := by
  decide +kernel

theorem step_1216_0 : step 0 [345264, 3696244] 3 80 9 23 5 [12, 9] = some (4, 80, 9, 23, 5, [12, 9]) := by
  decide +kernel

theorem step_1216_1 : step 1 [345264, 3696244] 3 80 9 23 5 [12, 9] = some (4, 296, 8, 22, 5, [10, 9]) := by
  decide +kernel

theorem step_1216_2 : step 2 [345264, 3696244] 3 80 9 23 5 [12, 9] = some (4, 512, 7, 19, 5, [8, 9]) := by
  decide +kernel

theorem step_1216_3 : step 3 [345264, 3696244] 3 80 9 23 5 [12, 9] = some (4, 728, 6, 14, 5, [6, 9]) := by
  decide +kernel

theorem step_1216_4 : step 4 [345264, 3696244] 3 80 9 23 5 [12, 9] = some (4, 944, 5, 7, 5, [4, 9]) := by
  decide +kernel

theorem step_1216_5 : step 5 [345264, 3696244] 3 80 9 23 5 [12, 9] = none := by
  decide +kernel

theorem shape_1216 : search 180 [345264, 3696244] 3 80 9 23 5 9 [12, 9] =
    (((((search 179 [345264, 3696244] 4 80 9 23 5 9 [12, 9] ++ search 179 [345264, 3696244] 4 296 8 22 5 9 [10, 9]) ++ search 179 [345264, 3696244] 4 512 7 19 5 9 [8, 9]) ++ search 179 [345264, 3696244] 4 728 6 14 5 9 [6, 9]) ++ search 179 [345264, 3696244] 4 944 5 7 5 9 [4, 9]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1216]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1216_0, step_1216_1, step_1216_2, step_1216_3, step_1216_4, step_1216_5]

theorem empty_1216 : search 180 [345264, 3696244] 3 80 9 23 5 9 [12, 9] = [] := by
  rw [shape_1216]
  rw [leaf_1217, leaf_1218, leaf_1219, leaf_1220, leaf_1221]
  rfl
