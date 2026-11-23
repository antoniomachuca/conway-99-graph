import Conway.Z11Kernel
import Conway.Z11Kernel.L8276
import Conway.Z11Kernel.L8277
import Conway.Z11Kernel.L8278
import Conway.Z11Kernel.E8279

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8275 : rowOpen [2015584, 2578394] 8 444746 3 9 [3, 3] = true := by
  decide +kernel

theorem step_8275_0 : step 0 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = some (9, 444746, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8275_1 : step 1 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = some (9, 2124362, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_8275_2 : step 2 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = some (9, 3803978, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_8275_3 : step 3 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = some (9, 5483594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8275_4 : step 4 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_8275_5 : step 5 [2015584, 2578394] 8 444746 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_8275 : search 175 [2015584, 2578394] 8 444746 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2578394] 9 444746 3 9 5 9 [3, 3] ++ search 174 [2015584, 2578394] 9 2124362 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2578394] 9 3803978 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2578394] 9 5483594 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8275]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8275_0, step_8275_1, step_8275_2, step_8275_3, step_8275_4, step_8275_5]

theorem empty_8275 : search 175 [2015584, 2578394] 8 444746 3 9 5 9 [3, 3] = [] := by
  rw [shape_8275]
  rw [leaf_8276, leaf_8277, leaf_8278, empty_8279]
  rfl
