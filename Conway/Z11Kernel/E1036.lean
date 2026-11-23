import Conway.Z11Kernel
import Conway.Z11Kernel.L1037
import Conway.Z11Kernel.L1038
import Conway.Z11Kernel.L1039
import Conway.Z11Kernel.L1040
import Conway.Z11Kernel.L1041

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1036 : rowOpen [345264, 345244] 4 446 8 22 [8, 8] = true := by
  decide +kernel

theorem step_1036_0 : step 0 [345264, 345244] 4 446 8 22 5 [8, 8] = some (5, 446, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_1036_1 : step 1 [345264, 345244] 4 446 8 22 5 [8, 8] = some (5, 1742, 7, 21, 5, [6, 6]) := by
  decide +kernel

theorem step_1036_2 : step 2 [345264, 345244] 4 446 8 22 5 [8, 8] = some (5, 3038, 6, 18, 5, [4, 4]) := by
  decide +kernel

theorem step_1036_3 : step 3 [345264, 345244] 4 446 8 22 5 [8, 8] = some (5, 4334, 5, 13, 5, [2, 2]) := by
  decide +kernel

theorem step_1036_4 : step 4 [345264, 345244] 4 446 8 22 5 [8, 8] = some (5, 5630, 4, 6, 5, [0, 0]) := by
  decide +kernel

theorem step_1036_5 : step 5 [345264, 345244] 4 446 8 22 5 [8, 8] = none := by
  decide +kernel

theorem shape_1036 : search 179 [345264, 345244] 4 446 8 22 5 9 [8, 8] =
    (((((search 178 [345264, 345244] 5 446 8 22 5 9 [8, 8] ++ search 178 [345264, 345244] 5 1742 7 21 5 9 [6, 6]) ++ search 178 [345264, 345244] 5 3038 6 18 5 9 [4, 4]) ++ search 178 [345264, 345244] 5 4334 5 13 5 9 [2, 2]) ++ search 178 [345264, 345244] 5 5630 4 6 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1036]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1036_0, step_1036_1, step_1036_2, step_1036_3, step_1036_4, step_1036_5]

theorem empty_1036 : search 179 [345264, 345244] 4 446 8 22 5 9 [8, 8] = [] := by
  rw [shape_1036]
  rw [leaf_1037, leaf_1038, leaf_1039, leaf_1040, leaf_1041]
  rfl
