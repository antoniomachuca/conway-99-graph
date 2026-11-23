import Conway.Z11Kernel
import Conway.Z11Kernel.L737
import Conway.Z11Kernel.L738
import Conway.Z11Kernel.L739

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_736 : rowOpen [337734] 6 16275 4 8 [2] = true := by
  decide +kernel

theorem step_736_0 : step 0 [337734] 6 16275 4 8 5 [2] = some (7, 16275, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_736_1 : step 1 [337734] 6 16275 4 8 5 [2] = some (7, 62931, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_736_2 : step 2 [337734] 6 16275 4 8 5 [2] = some (7, 109587, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_736_3 : step 3 [337734] 6 16275 4 8 5 [2] = none := by
  decide +kernel

theorem step_736_4 : step 4 [337734] 6 16275 4 8 5 [2] = none := by
  decide +kernel

theorem step_736_5 : step 5 [337734] 6 16275 4 8 5 [2] = none := by
  decide +kernel

theorem shape_736 : search 185 [337734] 6 16275 4 8 5 9 [2] =
    (((((search 184 [337734] 7 16275 4 8 5 9 [2] ++ search 184 [337734] 7 62931 3 7 5 9 [1]) ++ search 184 [337734] 7 109587 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_736]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_736_0, step_736_1, step_736_2, step_736_3, step_736_4, step_736_5]

theorem empty_736 : search 185 [337734] 6 16275 4 8 5 9 [2] = [] := by
  rw [shape_736]
  rw [leaf_737, leaf_738, leaf_739]
  rfl
