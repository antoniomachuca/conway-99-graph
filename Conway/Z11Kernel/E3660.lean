import Conway.Z11Kernel
import Conway.Z11Kernel.L3661
import Conway.Z11Kernel.L3662
import Conway.Z11Kernel.L3663
import Conway.Z11Kernel.L3664
import Conway.Z11Kernel.L3665

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3660 : rowOpen [2015584, 5937194, 2124794] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3660_0 : step 0 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3660_1 : step 1 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_3660_2 : step 2 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_3660_3 : step 3 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 10, 14]) := by
  decide +kernel

theorem step_3660_4 : step 4 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 7, 13]) := by
  decide +kernel

theorem step_3660_5 : step 5 [2015584, 5937194, 2124794] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3660 : search 172 [2015584, 5937194, 2124794] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 5937194, 2124794] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 5937194, 2124794] 5 1411 8 22 5 9 [8, 16, 16]) ++ search 171 [2015584, 5937194, 2124794] 5 2707 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 5937194, 2124794] 5 4003 6 14 5 9 [6, 10, 14]) ++ search 171 [2015584, 5937194, 2124794] 5 5299 5 7 5 9 [5, 7, 13]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3660]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3660_0, step_3660_1, step_3660_2, step_3660_3, step_3660_4, step_3660_5]

theorem empty_3660 : search 172 [2015584, 5937194, 2124794] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3660]
  rw [leaf_3661, leaf_3662, leaf_3663, leaf_3664, leaf_3665]
  rfl
