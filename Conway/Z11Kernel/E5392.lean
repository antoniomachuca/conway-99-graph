import Conway.Z11Kernel
import Conway.Z11Kernel.L5393
import Conway.Z11Kernel.L5394
import Conway.Z11Kernel.L5395
import Conway.Z11Kernel.L5396
import Conway.Z11Kernel.L5397
import Conway.Z11Kernel.L5398

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5392 : rowOpen [2015584, 3836594, 4225394] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_5392_0 : step 0 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_5392_1 : step 1 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_5392_2 : step 2 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 14, 14]) := by
  decide +kernel

theorem step_5392_3 : step 3 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 12, 12]) := by
  decide +kernel

theorem step_5392_4 : step 4 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 10, 10]) := by
  decide +kernel

theorem step_5392_5 : step 5 [2015584, 3836594, 4225394] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 8, 8]) := by
  decide +kernel

theorem shape_5392 : search 172 [2015584, 3836594, 4225394] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 3836594, 4225394] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 3836594, 4225394] 5 1381 8 24 5 9 [8, 16, 16]) ++ search 171 [2015584, 3836594, 4225394] 5 2677 7 21 5 9 [7, 14, 14]) ++ search 171 [2015584, 3836594, 4225394] 5 3973 6 16 5 9 [6, 12, 12]) ++ search 171 [2015584, 3836594, 4225394] 5 5269 5 9 5 9 [5, 10, 10]) ++ search 171 [2015584, 3836594, 4225394] 5 6565 4 0 5 9 [4, 8, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5392]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5392_0, step_5392_1, step_5392_2, step_5392_3, step_5392_4, step_5392_5]

theorem empty_5392 : search 172 [2015584, 3836594, 4225394] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_5392]
  rw [leaf_5393, leaf_5394, leaf_5395, leaf_5396, leaf_5397, leaf_5398]
  rfl
