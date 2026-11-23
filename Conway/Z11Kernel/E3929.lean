import Conway.Z11Kernel
import Conway.Z11Kernel.L3930
import Conway.Z11Kernel.E3931
import Conway.Z11Kernel.L3955
import Conway.Z11Kernel.L3956

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3929 : rowOpen [2015584, 2126954] 6 9722 7 19 [7, 9] = true := by
  decide +kernel

theorem step_3929_0 : step 0 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = some (7, 9722, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_3929_1 : step 1 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = some (7, 56378, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_3929_2 : step 2 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = some (7, 103034, 5, 15, 5, [5, 3]) := by
  decide +kernel

theorem step_3929_3 : step 3 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = some (7, 149690, 4, 10, 5, [4, 0]) := by
  decide +kernel

theorem step_3929_4 : step 4 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = none := by
  decide +kernel

theorem step_3929_5 : step 5 [2015584, 2126954] 6 9722 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_3929 : search 177 [2015584, 2126954] 6 9722 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2126954] 7 9722 7 19 5 9 [7, 9] ++ search 176 [2015584, 2126954] 7 56378 6 18 5 9 [6, 6]) ++ search 176 [2015584, 2126954] 7 103034 5 15 5 9 [5, 3]) ++ search 176 [2015584, 2126954] 7 149690 4 10 5 9 [4, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3929]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3929_0, step_3929_1, step_3929_2, step_3929_3, step_3929_4, step_3929_5]

theorem empty_3929 : search 177 [2015584, 2126954] 6 9722 7 19 5 9 [7, 9] = [] := by
  rw [shape_3929]
  rw [leaf_3930, empty_3931, leaf_3955, leaf_3956]
  rfl
