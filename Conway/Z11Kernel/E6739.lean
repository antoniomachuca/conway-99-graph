import Conway.Z11Kernel
import Conway.Z11Kernel.L6740
import Conway.Z11Kernel.L6741
import Conway.Z11Kernel.E6742

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6739 : rowOpen [2015584] 8 386642 2 4 [2] = true := by
  decide +kernel

theorem step_6739_0 : step 0 [2015584] 8 386642 2 4 5 [2] = some (9, 386642, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6739_1 : step 1 [2015584] 8 386642 2 4 5 [2] = some (9, 2066258, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6739_2 : step 2 [2015584] 8 386642 2 4 5 [2] = some (9, 3745874, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6739_3 : step 3 [2015584] 8 386642 2 4 5 [2] = none := by
  decide +kernel

theorem step_6739_4 : step 4 [2015584] 8 386642 2 4 5 [2] = none := by
  decide +kernel

theorem step_6739_5 : step 5 [2015584] 8 386642 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6739 : search 183 [2015584] 8 386642 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 386642 2 4 5 9 [2] ++ search 182 [2015584] 9 2066258 1 3 5 9 [1]) ++ search 182 [2015584] 9 3745874 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6739]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6739_0, step_6739_1, step_6739_2, step_6739_3, step_6739_4, step_6739_5]

theorem empty_6739 : search 183 [2015584] 8 386642 2 4 5 9 [2] = [] := by
  rw [shape_6739]
  rw [leaf_6740, leaf_6741, empty_6742]
  rfl
