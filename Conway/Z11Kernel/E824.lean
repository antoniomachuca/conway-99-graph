import Conway.Z11Kernel
import Conway.Z11Kernel.L825
import Conway.Z11Kernel.L826
import Conway.Z11Kernel.L827

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_824 : rowOpen [337734] 6 25071 3 5 [2] = true := by
  decide +kernel

theorem step_824_0 : step 0 [337734] 6 25071 3 5 5 [2] = some (7, 25071, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_824_1 : step 1 [337734] 6 25071 3 5 5 [2] = some (7, 71727, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_824_2 : step 2 [337734] 6 25071 3 5 5 [2] = some (7, 118383, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_824_3 : step 3 [337734] 6 25071 3 5 5 [2] = none := by
  decide +kernel

theorem step_824_4 : step 4 [337734] 6 25071 3 5 5 [2] = none := by
  decide +kernel

theorem step_824_5 : step 5 [337734] 6 25071 3 5 5 [2] = none := by
  decide +kernel

theorem shape_824 : search 185 [337734] 6 25071 3 5 5 9 [2] =
    (((((search 184 [337734] 7 25071 3 5 5 9 [2] ++ search 184 [337734] 7 71727 2 4 5 9 [1]) ++ search 184 [337734] 7 118383 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_824]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_824_0, step_824_1, step_824_2, step_824_3, step_824_4, step_824_5]

theorem empty_824 : search 185 [337734] 6 25071 3 5 5 9 [2] = [] := by
  rw [shape_824]
  rw [leaf_825, leaf_826, leaf_827]
  rfl
