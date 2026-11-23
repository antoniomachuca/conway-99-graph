import Conway.Z11Kernel
import Conway.Z11Kernel.L5435
import Conway.Z11Kernel.L5436
import Conway.Z11Kernel.L5437
import Conway.Z11Kernel.E5438

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5434 : rowOpen [2015584, 2436914] 8 586226 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5434_0 : step 0 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = some (9, 586226, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5434_1 : step 1 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = some (9, 2265842, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5434_2 : step 2 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = some (9, 3945458, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5434_3 : step 3 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = some (9, 5625074, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5434_4 : step 4 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5434_5 : step 5 [2015584, 2436914] 8 586226 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5434 : search 175 [2015584, 2436914] 8 586226 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2436914] 9 586226 3 9 5 9 [3, 3] ++ search 174 [2015584, 2436914] 9 2265842 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2436914] 9 3945458 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2436914] 9 5625074 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5434]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5434_0, step_5434_1, step_5434_2, step_5434_3, step_5434_4, step_5434_5]

theorem empty_5434 : search 175 [2015584, 2436914] 8 586226 3 9 5 9 [3, 3] = [] := by
  rw [shape_5434]
  rw [leaf_5435, leaf_5436, leaf_5437, empty_5438]
  rfl
