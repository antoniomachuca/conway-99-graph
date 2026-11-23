import Conway.Z11Kernel
import Conway.Z11Kernel.L1515
import Conway.Z11Kernel.E1516
import Conway.Z11Kernel.L1530

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1514 : rowOpen [2015844] 5 1744 5 7 [5] = true := by
  decide +kernel

theorem step_1514_0 : step 0 [2015844] 5 1744 5 7 5 [5] = some (6, 1744, 5, 7, 5, [5]) := by
  decide +kernel

theorem step_1514_1 : step 1 [2015844] 5 1744 5 7 5 [5] = some (6, 9520, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1514_2 : step 2 [2015844] 5 1744 5 7 5 [5] = some (6, 17296, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_1514_3 : step 3 [2015844] 5 1744 5 7 5 [5] = none := by
  decide +kernel

theorem step_1514_4 : step 4 [2015844] 5 1744 5 7 5 [5] = none := by
  decide +kernel

theorem step_1514_5 : step 5 [2015844] 5 1744 5 7 5 [5] = none := by
  decide +kernel

theorem shape_1514 : search 186 [2015844] 5 1744 5 7 5 9 [5] =
    (((((search 185 [2015844] 6 1744 5 7 5 9 [5] ++ search 185 [2015844] 6 9520 4 6 5 9 [4]) ++ search 185 [2015844] 6 17296 3 3 5 9 [3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1514]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1514_0, step_1514_1, step_1514_2, step_1514_3, step_1514_4, step_1514_5]

theorem empty_1514 : search 186 [2015844] 5 1744 5 7 5 9 [5] = [] := by
  rw [shape_1514]
  rw [leaf_1515, empty_1516, leaf_1530]
  rfl
