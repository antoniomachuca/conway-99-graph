import Conway.Z11Kernel
import Conway.Z11Kernel.L7046
import Conway.Z11Kernel.E7047
import Conway.Z11Kernel.L7060

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7045 : rowOpen [2015584, 4308554] 7 114266 3 5 [3, 7] = true := by
  decide +kernel

theorem step_7045_0 : step 0 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = some (8, 114266, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7045_1 : step 1 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = some (8, 394202, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7045_2 : step 2 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = some (8, 674138, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_7045_3 : step 3 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7045_4 : step 4 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7045_5 : step 5 [2015584, 4308554] 7 114266 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_7045 : search 176 [2015584, 4308554] 7 114266 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4308554] 8 114266 3 5 5 9 [3, 7] ++ search 175 [2015584, 4308554] 8 394202 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4308554] 8 674138 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7045]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7045_0, step_7045_1, step_7045_2, step_7045_3, step_7045_4, step_7045_5]

theorem empty_7045 : search 176 [2015584, 4308554] 7 114266 3 5 5 9 [3, 7] = [] := by
  rw [shape_7045]
  rw [leaf_7046, empty_7047, leaf_7060]
  rfl
