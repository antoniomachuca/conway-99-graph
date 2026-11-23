import Conway.Z11Kernel
import Conway.Z11Kernel.L5255
import Conway.Z11Kernel.L5256
import Conway.Z11Kernel.L5257
import Conway.Z11Kernel.L5258
import Conway.Z11Kernel.L5259
import Conway.Z11Kernel.L5260

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5254 : rowOpen [2015584, 4536434, 3525554] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_5254_0 : step 0 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_5254_1 : step 1 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_5254_2 : step 2 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 14, 14]) := by
  decide +kernel

theorem step_5254_3 : step 3 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 12, 12]) := by
  decide +kernel

theorem step_5254_4 : step 4 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 10, 10]) := by
  decide +kernel

theorem step_5254_5 : step 5 [2015584, 4536434, 3525554] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 8, 8]) := by
  decide +kernel

theorem shape_5254 : search 172 [2015584, 4536434, 3525554] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 4536434, 3525554] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 4536434, 3525554] 5 1381 8 24 5 9 [8, 16, 16]) ++ search 171 [2015584, 4536434, 3525554] 5 2677 7 21 5 9 [7, 14, 14]) ++ search 171 [2015584, 4536434, 3525554] 5 3973 6 16 5 9 [6, 12, 12]) ++ search 171 [2015584, 4536434, 3525554] 5 5269 5 9 5 9 [5, 10, 10]) ++ search 171 [2015584, 4536434, 3525554] 5 6565 4 0 5 9 [4, 8, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5254]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5254_0, step_5254_1, step_5254_2, step_5254_3, step_5254_4, step_5254_5]

theorem empty_5254 : search 172 [2015584, 4536434, 3525554] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_5254]
  rw [leaf_5255, leaf_5256, leaf_5257, leaf_5258, leaf_5259, leaf_5260]
  rfl
