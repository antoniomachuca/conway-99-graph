import Conway.Z11Kernel
import Conway.Z11Kernel.L3667
import Conway.Z11Kernel.L3668
import Conway.Z11Kernel.L3669
import Conway.Z11Kernel.L3670
import Conway.Z11Kernel.L3671

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3666 : rowOpen [2015584, 5937194, 2124794] 4 547 7 17 [7, 17, 11] = true := by
  decide +kernel

theorem step_3666_0 : step 0 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = some (5, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_3666_1 : step 1 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = some (5, 1843, 6, 16, 5, [6, 14, 10]) := by
  decide +kernel

theorem step_3666_2 : step 2 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = some (5, 3139, 5, 13, 5, [5, 11, 9]) := by
  decide +kernel

theorem step_3666_3 : step 3 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = some (5, 4435, 4, 8, 5, [4, 8, 8]) := by
  decide +kernel

theorem step_3666_4 : step 4 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = some (5, 5731, 3, 1, 5, [3, 5, 7]) := by
  decide +kernel

theorem step_3666_5 : step 5 [2015584, 5937194, 2124794] 4 547 7 17 5 [7, 17, 11] = none := by
  decide +kernel

theorem shape_3666 : search 172 [2015584, 5937194, 2124794] 4 547 7 17 5 9 [7, 17, 11] =
    (((((search 171 [2015584, 5937194, 2124794] 5 547 7 17 5 9 [7, 17, 11] ++ search 171 [2015584, 5937194, 2124794] 5 1843 6 16 5 9 [6, 14, 10]) ++ search 171 [2015584, 5937194, 2124794] 5 3139 5 13 5 9 [5, 11, 9]) ++ search 171 [2015584, 5937194, 2124794] 5 4435 4 8 5 9 [4, 8, 8]) ++ search 171 [2015584, 5937194, 2124794] 5 5731 3 1 5 9 [3, 5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3666]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3666_0, step_3666_1, step_3666_2, step_3666_3, step_3666_4, step_3666_5]

theorem empty_3666 : search 172 [2015584, 5937194, 2124794] 4 547 7 17 5 9 [7, 17, 11] = [] := by
  rw [shape_3666]
  rw [leaf_3667, leaf_3668, leaf_3669, leaf_3670, leaf_3671]
  rfl
