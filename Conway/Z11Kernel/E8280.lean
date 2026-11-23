import Conway.Z11Kernel
import Conway.Z11Kernel.E8281
import Conway.Z11Kernel.E8287
import Conway.Z11Kernel.L8292

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8280 : rowOpen [2015584, 2578394, 5483594] 3 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_8280_0 : step 0 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = some (4, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_8280_1 : step 1 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8280_2 : step 2 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = some (4, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8280_3 : step 3 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8280_4 : step 4 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = some (4, 919, 5, 3, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8280_5 : step 5 [2015584, 2578394, 5483594] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_8280 : search 173 [2015584, 2578394, 5483594] 3 55 9 23 5 9 [9, 17, 19] =
    (((((search 172 [2015584, 2578394, 5483594] 4 55 9 23 5 9 [9, 17, 19] ++ []) ++ search 172 [2015584, 2578394, 5483594] 4 487 7 17 5 9 [7, 11, 17]) ++ []) ++ search 172 [2015584, 2578394, 5483594] 4 919 5 3 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8280]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8280_0, step_8280_1, step_8280_2, step_8280_3, step_8280_4, step_8280_5]

theorem empty_8280 : search 173 [2015584, 2578394, 5483594] 3 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_8280]
  rw [empty_8281, empty_8287, leaf_8292]
  rfl
