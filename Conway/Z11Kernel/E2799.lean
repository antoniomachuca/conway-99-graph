import Conway.Z11Kernel
import Conway.Z11Kernel.L2800
import Conway.Z11Kernel.L2801
import Conway.Z11Kernel.E2802

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2799 : rowOpen [2015584, 4122794] 7 20090 4 8 [4, 8] = true := by
  decide +kernel

theorem step_2799_0 : step 0 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = some (8, 20090, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_2799_1 : step 1 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = some (8, 300026, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_2799_2 : step 2 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = some (8, 579962, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_2799_3 : step 3 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_2799_4 : step 4 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_2799_5 : step 5 [2015584, 4122794] 7 20090 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_2799 : search 176 [2015584, 4122794] 7 20090 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4122794] 8 20090 4 8 5 9 [4, 8] ++ search 175 [2015584, 4122794] 8 300026 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4122794] 8 579962 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2799]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2799_0, step_2799_1, step_2799_2, step_2799_3, step_2799_4, step_2799_5]

theorem empty_2799 : search 176 [2015584, 4122794] 7 20090 4 8 5 9 [4, 8] = [] := by
  rw [shape_2799]
  rw [leaf_2800, leaf_2801, empty_2802]
  rfl
