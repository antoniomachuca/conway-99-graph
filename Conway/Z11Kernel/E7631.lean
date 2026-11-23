import Conway.Z11Kernel
import Conway.Z11Kernel.L7632
import Conway.Z11Kernel.L7633
import Conway.Z11Kernel.L7634
import Conway.Z11Kernel.L7635
import Conway.Z11Kernel.L7636

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7631 : rowOpen [2015584, 4295594] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_7631_0 : step 0 [2015584, 4295594] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_7631_1 : step 1 [2015584, 4295594] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 15]) := by
  decide +kernel

theorem step_7631_2 : step 2 [2015584, 4295594] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 12]) := by
  decide +kernel

theorem step_7631_3 : step 3 [2015584, 4295594] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 9]) := by
  decide +kernel

theorem step_7631_4 : step 4 [2015584, 4295594] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 6]) := by
  decide +kernel

theorem step_7631_5 : step 5 [2015584, 4295594] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_7631 : search 180 [2015584, 4295594] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 4295594] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 4295594] 4 290 9 23 5 9 [7, 15]) ++ search 179 [2015584, 4295594] 4 506 8 20 5 9 [6, 12]) ++ search 179 [2015584, 4295594] 4 722 7 15 5 9 [5, 9]) ++ search 179 [2015584, 4295594] 4 938 6 8 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7631]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7631_0, step_7631_1, step_7631_2, step_7631_3, step_7631_4, step_7631_5]

theorem empty_7631 : search 180 [2015584, 4295594] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_7631]
  rw [leaf_7632, leaf_7633, leaf_7634, leaf_7635, leaf_7636]
  rfl
