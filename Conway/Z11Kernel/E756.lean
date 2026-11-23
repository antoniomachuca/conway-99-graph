import Conway.Z11Kernel
import Conway.Z11Kernel.L757
import Conway.Z11Kernel.E758
import Conway.Z11Kernel.L763
import Conway.Z11Kernel.L764

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_756 : rowOpen [337734] 4 327 7 15 [7] = true := by
  decide +kernel

theorem step_756_0 : step 0 [337734] 4 327 7 15 5 [7] = some (5, 327, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_756_1 : step 1 [337734] 4 327 7 15 5 [7] = some (5, 1623, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_756_2 : step 2 [337734] 4 327 7 15 5 [7] = some (5, 2919, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_756_3 : step 3 [337734] 4 327 7 15 5 [7] = some (5, 4215, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_756_4 : step 4 [337734] 4 327 7 15 5 [7] = none := by
  decide +kernel

theorem step_756_5 : step 5 [337734] 4 327 7 15 5 [7] = none := by
  decide +kernel

theorem shape_756 : search 187 [337734] 4 327 7 15 5 9 [7] =
    (((((search 186 [337734] 5 327 7 15 5 9 [7] ++ search 186 [337734] 5 1623 6 14 5 9 [5]) ++ search 186 [337734] 5 2919 5 11 5 9 [3]) ++ search 186 [337734] 5 4215 4 6 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_756]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_756_0, step_756_1, step_756_2, step_756_3, step_756_4, step_756_5]

theorem empty_756 : search 187 [337734] 4 327 7 15 5 9 [7] = [] := by
  rw [shape_756]
  rw [leaf_757, empty_758, leaf_763, leaf_764]
  rfl
