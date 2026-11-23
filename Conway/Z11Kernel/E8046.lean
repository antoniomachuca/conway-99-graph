import Conway.Z11Kernel
import Conway.Z11Kernel.L8047
import Conway.Z11Kernel.L8048
import Conway.Z11Kernel.E8049

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8046 : rowOpen [2015584] 8 119882 2 4 [2] = true := by
  decide +kernel

theorem step_8046_0 : step 0 [2015584] 8 119882 2 4 5 [2] = some (9, 119882, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8046_1 : step 1 [2015584] 8 119882 2 4 5 [2] = some (9, 1799498, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8046_2 : step 2 [2015584] 8 119882 2 4 5 [2] = some (9, 3479114, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8046_3 : step 3 [2015584] 8 119882 2 4 5 [2] = none := by
  decide +kernel

theorem step_8046_4 : step 4 [2015584] 8 119882 2 4 5 [2] = none := by
  decide +kernel

theorem step_8046_5 : step 5 [2015584] 8 119882 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8046 : search 183 [2015584] 8 119882 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 119882 2 4 5 9 [2] ++ search 182 [2015584] 9 1799498 1 3 5 9 [1]) ++ search 182 [2015584] 9 3479114 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8046]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8046_0, step_8046_1, step_8046_2, step_8046_3, step_8046_4, step_8046_5]

theorem empty_8046 : search 183 [2015584] 8 119882 2 4 5 9 [2] = [] := by
  rw [shape_8046]
  rw [leaf_8047, leaf_8048, empty_8049]
  rfl
