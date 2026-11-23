import Conway.Z11Kernel
import Conway.Z11Kernel.L8266
import Conway.Z11Kernel.L8267
import Conway.Z11Kernel.L8268
import Conway.Z11Kernel.E8269
import Conway.Z11Kernel.L8295
import Conway.Z11Kernel.L8296

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8265 : rowOpen [2015584, 2578394] 5 1514 10 28 [10, 12] = true := by
  decide +kernel

theorem step_8265_0 : step 0 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8265_1 : step 1 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 9290, 9, 27, 5, [9, 11]) := by
  decide +kernel

theorem step_8265_2 : step 2 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 17066, 8, 24, 5, [8, 10]) := by
  decide +kernel

theorem step_8265_3 : step 3 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 24842, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_8265_4 : step 4 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 32618, 6, 12, 5, [6, 8]) := by
  decide +kernel

theorem step_8265_5 : step 5 [2015584, 2578394] 5 1514 10 28 5 [10, 12] = some (6, 40394, 5, 3, 5, [5, 7]) := by
  decide +kernel

theorem shape_8265 : search 178 [2015584, 2578394] 5 1514 10 28 5 9 [10, 12] =
    (((((search 177 [2015584, 2578394] 6 1514 10 28 5 9 [10, 12] ++ search 177 [2015584, 2578394] 6 9290 9 27 5 9 [9, 11]) ++ search 177 [2015584, 2578394] 6 17066 8 24 5 9 [8, 10]) ++ search 177 [2015584, 2578394] 6 24842 7 19 5 9 [7, 9]) ++ search 177 [2015584, 2578394] 6 32618 6 12 5 9 [6, 8]) ++ search 177 [2015584, 2578394] 6 40394 5 3 5 9 [5, 7]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8265]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8265_0, step_8265_1, step_8265_2, step_8265_3, step_8265_4, step_8265_5]

theorem empty_8265 : search 178 [2015584, 2578394] 5 1514 10 28 5 9 [10, 12] = [] := by
  rw [shape_8265]
  rw [leaf_8266, leaf_8267, leaf_8268, empty_8269, leaf_8295, leaf_8296]
  rfl
