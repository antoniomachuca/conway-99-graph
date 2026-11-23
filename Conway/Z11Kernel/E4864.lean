import Conway.Z11Kernel
import Conway.Z11Kernel.L4865
import Conway.Z11Kernel.L4866
import Conway.Z11Kernel.L4867
import Conway.Z11Kernel.E4868

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4864 : rowOpen [2015584, 2443394] 8 579746 3 9 [3, 3] = true := by
  decide +kernel

theorem step_4864_0 : step 0 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = some (9, 579746, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4864_1 : step 1 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = some (9, 2259362, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_4864_2 : step 2 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = some (9, 3938978, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_4864_3 : step 3 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = some (9, 5618594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4864_4 : step 4 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_4864_5 : step 5 [2015584, 2443394] 8 579746 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_4864 : search 175 [2015584, 2443394] 8 579746 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2443394] 9 579746 3 9 5 9 [3, 3] ++ search 174 [2015584, 2443394] 9 2259362 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2443394] 9 3938978 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2443394] 9 5618594 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4864]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4864_0, step_4864_1, step_4864_2, step_4864_3, step_4864_4, step_4864_5]

theorem empty_4864 : search 175 [2015584, 2443394] 8 579746 3 9 5 9 [3, 3] = [] := by
  rw [shape_4864]
  rw [leaf_4865, leaf_4866, leaf_4867, empty_4868]
  rfl
