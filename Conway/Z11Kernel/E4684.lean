import Conway.Z11Kernel
import Conway.Z11Kernel.L4685
import Conway.Z11Kernel.L4686
import Conway.Z11Kernel.L4687
import Conway.Z11Kernel.L4688
import Conway.Z11Kernel.L4689
import Conway.Z11Kernel.L4690

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4684 : rowOpen [2015584, 4542914, 3519074] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_4684_0 : step 0 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_4684_1 : step 1 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_4684_2 : step 2 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 16, 12]) := by
  decide +kernel

theorem step_4684_3 : step 3 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 15, 9]) := by
  decide +kernel

theorem step_4684_4 : step 4 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 14, 6]) := by
  decide +kernel

theorem step_4684_5 : step 5 [2015584, 4542914, 3519074] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 13, 3]) := by
  decide +kernel

theorem shape_4684 : search 172 [2015584, 4542914, 3519074] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 4542914, 3519074] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 4542914, 3519074] 5 1381 8 24 5 9 [8, 17, 15]) ++ search 171 [2015584, 4542914, 3519074] 5 2677 7 21 5 9 [7, 16, 12]) ++ search 171 [2015584, 4542914, 3519074] 5 3973 6 16 5 9 [6, 15, 9]) ++ search 171 [2015584, 4542914, 3519074] 5 5269 5 9 5 9 [5, 14, 6]) ++ search 171 [2015584, 4542914, 3519074] 5 6565 4 0 5 9 [4, 13, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4684]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4684_0, step_4684_1, step_4684_2, step_4684_3, step_4684_4, step_4684_5]

theorem empty_4684 : search 172 [2015584, 4542914, 3519074] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_4684]
  rw [leaf_4685, leaf_4686, leaf_4687, leaf_4688, leaf_4689, leaf_4690]
  rfl
