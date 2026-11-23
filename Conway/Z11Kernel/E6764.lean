import Conway.Z11Kernel
import Conway.Z11Kernel.L6765
import Conway.Z11Kernel.L6766
import Conway.Z11Kernel.L6767
import Conway.Z11Kernel.L6768
import Conway.Z11Kernel.L6769

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6764 : rowOpen [2015584, 3745874, 4316114] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_6764_0 : step 0 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_6764_1 : step 1 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 14, 18]) := by
  decide +kernel

theorem step_6764_2 : step 2 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 10, 18]) := by
  decide +kernel

theorem step_6764_3 : step 3 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 6, 18]) := by
  decide +kernel

theorem step_6764_4 : step 4 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 2, 18]) := by
  decide +kernel

theorem step_6764_5 : step 5 [2015584, 3745874, 4316114] 4 85 9 25 5 [9, 18, 18] = none := by
  decide +kernel

theorem shape_6764 : search 172 [2015584, 3745874, 4316114] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 3745874, 4316114] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 3745874, 4316114] 5 1381 8 24 5 9 [8, 14, 18]) ++ search 171 [2015584, 3745874, 4316114] 5 2677 7 21 5 9 [7, 10, 18]) ++ search 171 [2015584, 3745874, 4316114] 5 3973 6 16 5 9 [6, 6, 18]) ++ search 171 [2015584, 3745874, 4316114] 5 5269 5 9 5 9 [5, 2, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6764]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6764_0, step_6764_1, step_6764_2, step_6764_3, step_6764_4, step_6764_5]

theorem empty_6764 : search 172 [2015584, 3745874, 4316114] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_6764]
  rw [leaf_6765, leaf_6766, leaf_6767, leaf_6768, leaf_6769]
  rfl
