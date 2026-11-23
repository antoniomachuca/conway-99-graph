import Conway.Z11Kernel
import Conway.Z11Kernel.L4325
import Conway.Z11Kernel.L4326
import Conway.Z11Kernel.E4327
import Conway.Z11Kernel.E4370

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4324 : rowOpen [2015584] 7 117074 5 13 [5] = true := by
  decide +kernel

theorem step_4324_0 : step 0 [2015584] 7 117074 5 13 5 [5] = some (8, 117074, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_4324_1 : step 1 [2015584] 7 117074 5 13 5 [5] = some (8, 397010, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_4324_2 : step 2 [2015584] 7 117074 5 13 5 [5] = some (8, 676946, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4324_3 : step 3 [2015584] 7 117074 5 13 5 [5] = some (8, 956882, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4324_4 : step 4 [2015584] 7 117074 5 13 5 [5] = none := by
  decide +kernel

theorem step_4324_5 : step 5 [2015584] 7 117074 5 13 5 [5] = none := by
  decide +kernel

theorem shape_4324 : search 184 [2015584] 7 117074 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 117074 5 13 5 9 [5] ++ search 183 [2015584] 8 397010 4 12 5 9 [4]) ++ search 183 [2015584] 8 676946 3 9 5 9 [3]) ++ search 183 [2015584] 8 956882 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4324]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4324_0, step_4324_1, step_4324_2, step_4324_3, step_4324_4, step_4324_5]

theorem empty_4324 : search 184 [2015584] 7 117074 5 13 5 9 [5] = [] := by
  rw [shape_4324]
  rw [leaf_4325, leaf_4326, empty_4327, empty_4370]
  rfl
