import Conway.Z11Kernel
import Conway.Z11Kernel.E639
import Conway.Z11Kernel.E779
import Conway.Z11Kernel.L977

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_638 : rowOpen [337734] 1 3 11 25 [19] = true := by
  decide +kernel

theorem step_638_0 : step 0 [337734] 1 3 11 25 5 [19] = some (2, 3, 11, 25, 5, [19]) := by
  decide +kernel

theorem step_638_1 : step 1 [337734] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem step_638_2 : step 2 [337734] 1 3 11 25 5 [19] = some (2, 15, 9, 19, 5, [13]) := by
  decide +kernel

theorem step_638_3 : step 3 [337734] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem step_638_4 : step 4 [337734] 1 3 11 25 5 [19] = some (2, 27, 7, 5, 5, [7]) := by
  decide +kernel

theorem step_638_5 : step 5 [337734] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem shape_638 : search 190 [337734] 1 3 11 25 5 9 [19] =
    (((((search 189 [337734] 2 3 11 25 5 9 [19] ++ []) ++ search 189 [337734] 2 15 9 19 5 9 [13]) ++ []) ++ search 189 [337734] 2 27 7 5 5 9 [7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_638]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_638_0, step_638_1, step_638_2, step_638_3, step_638_4, step_638_5]

theorem empty_638 : search 190 [337734] 1 3 11 25 5 9 [19] = [] := by
  rw [shape_638]
  rw [empty_639, empty_779, leaf_977]
  rfl
