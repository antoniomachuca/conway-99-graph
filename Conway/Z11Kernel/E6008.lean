import Conway.Z11Kernel
import Conway.Z11Kernel.L6009
import Conway.Z11Kernel.L6010
import Conway.Z11Kernel.L6011
import Conway.Z11Kernel.E6012
import Conway.Z11Kernel.L6030

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6008 : rowOpen [2015584, 3719954] 6 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_6008_0 : step 0 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = some (7, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6008_1 : step 1 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = some (7, 49682, 7, 21, 5, [7, 9]) := by
  decide +kernel

theorem step_6008_2 : step 2 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = some (7, 96338, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_6008_3 : step 3 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = some (7, 142994, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6008_4 : step 4 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = some (7, 189650, 4, 6, 5, [4, 6]) := by
  decide +kernel

theorem step_6008_5 : step 5 [2015584, 3719954] 6 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_6008 : search 177 [2015584, 3719954] 6 3026 8 22 5 9 [8, 10] =
    (((((search 176 [2015584, 3719954] 7 3026 8 22 5 9 [8, 10] ++ search 176 [2015584, 3719954] 7 49682 7 21 5 9 [7, 9]) ++ search 176 [2015584, 3719954] 7 96338 6 18 5 9 [6, 8]) ++ search 176 [2015584, 3719954] 7 142994 5 13 5 9 [5, 7]) ++ search 176 [2015584, 3719954] 7 189650 4 6 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6008]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6008_0, step_6008_1, step_6008_2, step_6008_3, step_6008_4, step_6008_5]

theorem empty_6008 : search 177 [2015584, 3719954] 6 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_6008]
  rw [leaf_6009, leaf_6010, leaf_6011, empty_6012, leaf_6030]
  rfl
