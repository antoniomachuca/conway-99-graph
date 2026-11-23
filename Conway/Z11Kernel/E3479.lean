import Conway.Z11Kernel
import Conway.Z11Kernel.L3480
import Conway.Z11Kernel.E3481
import Conway.Z11Kernel.E3531
import Conway.Z11Kernel.L3624

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3479 : rowOpen [2015584] 6 33914 5 9 [5] = true := by
  decide +kernel

theorem step_3479_0 : step 0 [2015584] 6 33914 5 9 5 [5] = some (7, 33914, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_3479_1 : step 1 [2015584] 6 33914 5 9 5 [5] = some (7, 80570, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_3479_2 : step 2 [2015584] 6 33914 5 9 5 [5] = some (7, 127226, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_3479_3 : step 3 [2015584] 6 33914 5 9 5 [5] = some (7, 173882, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_3479_4 : step 4 [2015584] 6 33914 5 9 5 [5] = none := by
  decide +kernel

theorem step_3479_5 : step 5 [2015584] 6 33914 5 9 5 [5] = none := by
  decide +kernel

theorem shape_3479 : search 185 [2015584] 6 33914 5 9 5 9 [5] =
    (((((search 184 [2015584] 7 33914 5 9 5 9 [5] ++ search 184 [2015584] 7 80570 4 8 5 9 [4]) ++ search 184 [2015584] 7 127226 3 5 5 9 [3]) ++ search 184 [2015584] 7 173882 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3479]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3479_0, step_3479_1, step_3479_2, step_3479_3, step_3479_4, step_3479_5]

theorem empty_3479 : search 185 [2015584] 6 33914 5 9 5 9 [5] = [] := by
  rw [shape_3479]
  rw [leaf_3480, empty_3481, empty_3531, leaf_3624]
  rfl
