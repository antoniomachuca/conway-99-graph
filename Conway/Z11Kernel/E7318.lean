import Conway.Z11Kernel
import Conway.Z11Kernel.L7319
import Conway.Z11Kernel.E7320
import Conway.Z11Kernel.L7342
import Conway.Z11Kernel.L7343

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7318 : rowOpen [2015584, 2669114] 6 27434 5 11 [5, 9] = true := by
  decide +kernel

theorem step_7318_0 : step 0 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = some (7, 27434, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_7318_1 : step 1 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = some (7, 74090, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7318_2 : step 2 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = some (7, 120746, 3, 7, 5, [3, 3]) := by
  decide +kernel

theorem step_7318_3 : step 3 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = some (7, 167402, 2, 2, 5, [2, 0]) := by
  decide +kernel

theorem step_7318_4 : step 4 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_7318_5 : step 5 [2015584, 2669114] 6 27434 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_7318 : search 177 [2015584, 2669114] 6 27434 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 2669114] 7 27434 5 11 5 9 [5, 9] ++ search 176 [2015584, 2669114] 7 74090 4 10 5 9 [4, 6]) ++ search 176 [2015584, 2669114] 7 120746 3 7 5 9 [3, 3]) ++ search 176 [2015584, 2669114] 7 167402 2 2 5 9 [2, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7318]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7318_0, step_7318_1, step_7318_2, step_7318_3, step_7318_4, step_7318_5]

theorem empty_7318 : search 177 [2015584, 2669114] 6 27434 5 11 5 9 [5, 9] = [] := by
  rw [shape_7318]
  rw [leaf_7319, empty_7320, leaf_7342, leaf_7343]
  rfl
