import Conway.Z11Kernel
import Conway.Z11Kernel.L6618
import Conway.Z11Kernel.L6619
import Conway.Z11Kernel.L6620
import Conway.Z11Kernel.L6621
import Conway.Z11Kernel.E6622

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6617 : rowOpen [2015584, 3480194] 7 102818 6 20 [6, 4] = true := by
  decide +kernel

theorem step_6617_0 : step 0 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = some (8, 102818, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_6617_1 : step 1 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = some (8, 382754, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_6617_2 : step 2 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = some (8, 662690, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_6617_3 : step 3 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = some (8, 942626, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_6617_4 : step 4 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = some (8, 1222562, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6617_5 : step 5 [2015584, 3480194] 7 102818 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_6617 : search 176 [2015584, 3480194] 7 102818 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3480194] 8 102818 6 20 5 9 [6, 4] ++ search 175 [2015584, 3480194] 8 382754 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3480194] 8 662690 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3480194] 8 942626 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3480194] 8 1222562 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6617]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6617_0, step_6617_1, step_6617_2, step_6617_3, step_6617_4, step_6617_5]

theorem empty_6617 : search 176 [2015584, 3480194] 7 102818 6 20 5 9 [6, 4] = [] := by
  rw [shape_6617]
  rw [leaf_6618, leaf_6619, leaf_6620, leaf_6621, empty_6622]
  rfl
