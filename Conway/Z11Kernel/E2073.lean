import Conway.Z11Kernel
import Conway.Z11Kernel.E2074
import Conway.Z11Kernel.L2080
import Conway.Z11Kernel.L2081
import Conway.Z11Kernel.L2082
import Conway.Z11Kernel.L2083

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2073 : rowOpen [336194, 2350984] 4 512 7 19 [4, 11] = true := by
  decide +kernel

theorem step_2073_0 : step 0 [336194, 2350984] 4 512 7 19 5 [4, 11] = some (5, 512, 7, 19, 5, [4, 11]) := by
  decide +kernel

theorem step_2073_1 : step 1 [336194, 2350984] 4 512 7 19 5 [4, 11] = some (5, 1808, 6, 18, 5, [3, 9]) := by
  decide +kernel

theorem step_2073_2 : step 2 [336194, 2350984] 4 512 7 19 5 [4, 11] = some (5, 3104, 5, 15, 5, [2, 7]) := by
  decide +kernel

theorem step_2073_3 : step 3 [336194, 2350984] 4 512 7 19 5 [4, 11] = some (5, 4400, 4, 10, 5, [1, 5]) := by
  decide +kernel

theorem step_2073_4 : step 4 [336194, 2350984] 4 512 7 19 5 [4, 11] = some (5, 5696, 3, 3, 5, [0, 3]) := by
  decide +kernel

theorem step_2073_5 : step 5 [336194, 2350984] 4 512 7 19 5 [4, 11] = none := by
  decide +kernel

theorem shape_2073 : search 179 [336194, 2350984] 4 512 7 19 5 9 [4, 11] =
    (((((search 178 [336194, 2350984] 5 512 7 19 5 9 [4, 11] ++ search 178 [336194, 2350984] 5 1808 6 18 5 9 [3, 9]) ++ search 178 [336194, 2350984] 5 3104 5 15 5 9 [2, 7]) ++ search 178 [336194, 2350984] 5 4400 4 10 5 9 [1, 5]) ++ search 178 [336194, 2350984] 5 5696 3 3 5 9 [0, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2073]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2073_0, step_2073_1, step_2073_2, step_2073_3, step_2073_4, step_2073_5]

theorem empty_2073 : search 179 [336194, 2350984] 4 512 7 19 5 9 [4, 11] = [] := by
  rw [shape_2073]
  rw [empty_2074, leaf_2080, leaf_2081, leaf_2082, leaf_2083]
  rfl
