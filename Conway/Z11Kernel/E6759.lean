import Conway.Z11Kernel
import Conway.Z11Kernel.L6760
import Conway.Z11Kernel.L6761
import Conway.Z11Kernel.E6762

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6759 : rowOpen [2015584, 3745874] 8 956882 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6759_0 : step 0 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = some (9, 956882, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6759_1 : step 1 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = some (9, 2636498, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6759_2 : step 2 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = some (9, 4316114, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6759_3 : step 3 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6759_4 : step 4 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6759_5 : step 5 [2015584, 3745874] 8 956882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6759 : search 175 [2015584, 3745874] 8 956882 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3745874] 9 956882 2 4 5 9 [2, 4] ++ search 174 [2015584, 3745874] 9 2636498 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3745874] 9 4316114 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6759]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6759_0, step_6759_1, step_6759_2, step_6759_3, step_6759_4, step_6759_5]

theorem empty_6759 : search 175 [2015584, 3745874] 8 956882 2 4 5 9 [2, 4] = [] := by
  rw [shape_6759]
  rw [leaf_6760, leaf_6761, empty_6762]
  rfl
