import Conway.Z11Kernel
import Conway.Z11Kernel.E6385
import Conway.Z11Kernel.L6431
import Conway.Z11Kernel.L6432
import Conway.Z11Kernel.E6433

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6384 : rowOpen [2015584] 7 113186 3 9 [3] = true := by
  decide +kernel

theorem step_6384_0 : step 0 [2015584] 7 113186 3 9 5 [3] = some (8, 113186, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6384_1 : step 1 [2015584] 7 113186 3 9 5 [3] = some (8, 393122, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_6384_2 : step 2 [2015584] 7 113186 3 9 5 [3] = some (8, 673058, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_6384_3 : step 3 [2015584] 7 113186 3 9 5 [3] = some (8, 952994, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6384_4 : step 4 [2015584] 7 113186 3 9 5 [3] = none := by
  decide +kernel

theorem step_6384_5 : step 5 [2015584] 7 113186 3 9 5 [3] = none := by
  decide +kernel

theorem shape_6384 : search 184 [2015584] 7 113186 3 9 5 9 [3] =
    (((((search 183 [2015584] 8 113186 3 9 5 9 [3] ++ search 183 [2015584] 8 393122 2 8 5 9 [2]) ++ search 183 [2015584] 8 673058 1 5 5 9 [1]) ++ search 183 [2015584] 8 952994 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6384]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6384_0, step_6384_1, step_6384_2, step_6384_3, step_6384_4, step_6384_5]

theorem empty_6384 : search 184 [2015584] 7 113186 3 9 5 9 [3] = [] := by
  rw [shape_6384]
  rw [empty_6385, leaf_6431, leaf_6432, empty_6433]
  rfl
