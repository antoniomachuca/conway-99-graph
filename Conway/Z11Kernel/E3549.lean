import Conway.Z11Kernel
import Conway.Z11Kernel.L3550
import Conway.Z11Kernel.L3551
import Conway.Z11Kernel.L3552
import Conway.Z11Kernel.E3553

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3549 : rowOpen [2015584, 3766394] 7 96554 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3549_0 : step 0 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = some (8, 96554, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3549_1 : step 1 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = some (8, 376490, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_3549_2 : step 2 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = some (8, 656426, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3549_3 : step 3 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = some (8, 936362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3549_4 : step 4 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3549_5 : step 5 [2015584, 3766394] 7 96554 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3549 : search 176 [2015584, 3766394] 7 96554 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3766394] 8 96554 5 13 5 9 [5, 7] ++ search 175 [2015584, 3766394] 8 376490 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3766394] 8 656426 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3766394] 8 936362 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3549]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3549_0, step_3549_1, step_3549_2, step_3549_3, step_3549_4, step_3549_5]

theorem empty_3549 : search 176 [2015584, 3766394] 7 96554 5 13 5 9 [5, 7] = [] := by
  rw [shape_3549]
  rw [leaf_3550, leaf_3551, leaf_3552, empty_3553]
  rfl
