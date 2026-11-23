import Conway.Z11Kernel
import Conway.Z11Kernel.L3877
import Conway.Z11Kernel.E3878
import Conway.Z11Kernel.L3897

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3876 : rowOpen [2015584, 2593514] 7 149690 4 10 [4, 6] = true := by
  decide +kernel

theorem step_3876_0 : step 0 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = some (8, 149690, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3876_1 : step 1 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = some (8, 429626, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3876_2 : step 2 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = some (8, 709562, 2, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_3876_3 : step 3 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_3876_4 : step 4 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_3876_5 : step 5 [2015584, 2593514] 7 149690 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_3876 : search 176 [2015584, 2593514] 7 149690 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 2593514] 8 149690 4 10 5 9 [4, 6] ++ search 175 [2015584, 2593514] 8 429626 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2593514] 8 709562 2 6 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3876]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3876_0, step_3876_1, step_3876_2, step_3876_3, step_3876_4, step_3876_5]

theorem empty_3876 : search 176 [2015584, 2593514] 7 149690 4 10 5 9 [4, 6] = [] := by
  rw [shape_3876]
  rw [leaf_3877, empty_3878, leaf_3897]
  rfl
