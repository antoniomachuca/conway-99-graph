import Conway.Z11Kernel
import Conway.Z11Kernel.L5721
import Conway.Z11Kernel.L5722
import Conway.Z11Kernel.E5723
import Conway.Z11Kernel.E5767

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5720 : rowOpen [2015584] 7 26354 5 13 [5] = true := by
  decide +kernel

theorem step_5720_0 : step 0 [2015584] 7 26354 5 13 5 [5] = some (8, 26354, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_5720_1 : step 1 [2015584] 7 26354 5 13 5 [5] = some (8, 306290, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_5720_2 : step 2 [2015584] 7 26354 5 13 5 [5] = some (8, 586226, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5720_3 : step 3 [2015584] 7 26354 5 13 5 [5] = some (8, 866162, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5720_4 : step 4 [2015584] 7 26354 5 13 5 [5] = none := by
  decide +kernel

theorem step_5720_5 : step 5 [2015584] 7 26354 5 13 5 [5] = none := by
  decide +kernel

theorem shape_5720 : search 184 [2015584] 7 26354 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 26354 5 13 5 9 [5] ++ search 183 [2015584] 8 306290 4 12 5 9 [4]) ++ search 183 [2015584] 8 586226 3 9 5 9 [3]) ++ search 183 [2015584] 8 866162 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5720]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5720_0, step_5720_1, step_5720_2, step_5720_3, step_5720_4, step_5720_5]

theorem empty_5720 : search 184 [2015584] 7 26354 5 13 5 9 [5] = [] := by
  rw [shape_5720]
  rw [leaf_5721, leaf_5722, empty_5723, empty_5767]
  rfl
