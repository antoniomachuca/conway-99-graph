import Conway.Z11Kernel
import Conway.Z11Kernel.L3764
import Conway.Z11Kernel.L3765
import Conway.Z11Kernel.L3766
import Conway.Z11Kernel.E3767

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3763 : rowOpen [2015584, 2671274] 8 351866 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3763_0 : step 0 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = some (9, 351866, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3763_1 : step 1 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = some (9, 2031482, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3763_2 : step 2 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = some (9, 3711098, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3763_3 : step 3 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = some (9, 5390714, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3763_4 : step 4 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3763_5 : step 5 [2015584, 2671274] 8 351866 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3763 : search 175 [2015584, 2671274] 8 351866 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2671274] 9 351866 3 9 5 9 [3, 3] ++ search 174 [2015584, 2671274] 9 2031482 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2671274] 9 3711098 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2671274] 9 5390714 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3763]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3763_0, step_3763_1, step_3763_2, step_3763_3, step_3763_4, step_3763_5]

theorem empty_3763 : search 175 [2015584, 2671274] 8 351866 3 9 5 9 [3, 3] = [] := by
  rw [shape_3763]
  rw [leaf_3764, leaf_3765, leaf_3766, empty_3767]
  rfl
