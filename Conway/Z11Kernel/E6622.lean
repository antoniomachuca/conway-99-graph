import Conway.Z11Kernel
import Conway.Z11Kernel.L6623
import Conway.Z11Kernel.L6624
import Conway.Z11Kernel.E6625

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6622 : rowOpen [2015584, 3480194] 8 1222562 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6622_0 : step 0 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = some (9, 1222562, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6622_1 : step 1 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = some (9, 2902178, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6622_2 : step 2 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = some (9, 4581794, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6622_3 : step 3 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6622_4 : step 4 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6622_5 : step 5 [2015584, 3480194] 8 1222562 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6622 : search 175 [2015584, 3480194] 8 1222562 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3480194] 9 1222562 2 4 5 9 [2, 4] ++ search 174 [2015584, 3480194] 9 2902178 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3480194] 9 4581794 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6622]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6622_0, step_6622_1, step_6622_2, step_6622_3, step_6622_4, step_6622_5]

theorem empty_6622 : search 175 [2015584, 3480194] 8 1222562 2 4 5 9 [2, 4] = [] := by
  rw [shape_6622]
  rw [leaf_6623, leaf_6624, empty_6625]
  rfl
