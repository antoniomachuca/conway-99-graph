import Conway.Z11Kernel
import Conway.Z11Kernel.E640
import Conway.Z11Kernel.E652
import Conway.Z11Kernel.E696
import Conway.Z11Kernel.E749
import Conway.Z11Kernel.L777
import Conway.Z11Kernel.L778

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_639 : rowOpen [337734] 2 3 11 25 [19] = true := by
  decide +kernel

theorem step_639_0 : step 0 [337734] 2 3 11 25 5 [19] = some (3, 3, 11, 25, 5, [19]) := by
  decide +kernel

theorem step_639_1 : step 1 [337734] 2 3 11 25 5 [19] = some (3, 39, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_639_2 : step 2 [337734] 2 3 11 25 5 [19] = some (3, 75, 9, 21, 5, [13]) := by
  decide +kernel

theorem step_639_3 : step 3 [337734] 2 3 11 25 5 [19] = some (3, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_639_4 : step 4 [337734] 2 3 11 25 5 [19] = some (3, 147, 7, 9, 5, [7]) := by
  decide +kernel

theorem step_639_5 : step 5 [337734] 2 3 11 25 5 [19] = some (3, 183, 6, 0, 5, [4]) := by
  decide +kernel

theorem shape_639 : search 189 [337734] 2 3 11 25 5 9 [19] =
    (((((search 188 [337734] 3 3 11 25 5 9 [19] ++ search 188 [337734] 3 39 10 24 5 9 [16]) ++ search 188 [337734] 3 75 9 21 5 9 [13]) ++ search 188 [337734] 3 111 8 16 5 9 [10]) ++ search 188 [337734] 3 147 7 9 5 9 [7]) ++ search 188 [337734] 3 183 6 0 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_639]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_639_0, step_639_1, step_639_2, step_639_3, step_639_4, step_639_5]

theorem empty_639 : search 189 [337734] 2 3 11 25 5 9 [19] = [] := by
  rw [shape_639]
  rw [empty_640, empty_652, empty_696, empty_749, leaf_777, leaf_778]
  rfl
