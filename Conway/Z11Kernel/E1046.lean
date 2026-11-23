import Conway.Z11Kernel
import Conway.Z11Kernel.L1047
import Conway.Z11Kernel.L1048
import Conway.Z11Kernel.L1049
import Conway.Z11Kernel.L1050
import Conway.Z11Kernel.L1051

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1046 : rowOpen [345264, 345244] 4 86 8 20 [8, 8] = true := by
  decide +kernel

theorem step_1046_0 : step 0 [345264, 345244] 4 86 8 20 5 [8, 8] = some (5, 86, 8, 20, 5, [8, 8]) := by
  decide +kernel

theorem step_1046_1 : step 1 [345264, 345244] 4 86 8 20 5 [8, 8] = some (5, 1382, 7, 19, 5, [6, 6]) := by
  decide +kernel

theorem step_1046_2 : step 2 [345264, 345244] 4 86 8 20 5 [8, 8] = some (5, 2678, 6, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_1046_3 : step 3 [345264, 345244] 4 86 8 20 5 [8, 8] = some (5, 3974, 5, 11, 5, [2, 2]) := by
  decide +kernel

theorem step_1046_4 : step 4 [345264, 345244] 4 86 8 20 5 [8, 8] = some (5, 5270, 4, 4, 5, [0, 0]) := by
  decide +kernel

theorem step_1046_5 : step 5 [345264, 345244] 4 86 8 20 5 [8, 8] = none := by
  decide +kernel

theorem shape_1046 : search 179 [345264, 345244] 4 86 8 20 5 9 [8, 8] =
    (((((search 178 [345264, 345244] 5 86 8 20 5 9 [8, 8] ++ search 178 [345264, 345244] 5 1382 7 19 5 9 [6, 6]) ++ search 178 [345264, 345244] 5 2678 6 16 5 9 [4, 4]) ++ search 178 [345264, 345244] 5 3974 5 11 5 9 [2, 2]) ++ search 178 [345264, 345244] 5 5270 4 4 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1046]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1046_0, step_1046_1, step_1046_2, step_1046_3, step_1046_4, step_1046_5]

theorem empty_1046 : search 179 [345264, 345244] 4 86 8 20 5 9 [8, 8] = [] := by
  rw [shape_1046]
  rw [leaf_1047, leaf_1048, leaf_1049, leaf_1050, leaf_1051]
  rfl
