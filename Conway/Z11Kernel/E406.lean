import Conway.Z11Kernel
import Conway.Z11Kernel.L407
import Conway.Z11Kernel.L408
import Conway.Z11Kernel.L409

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_406 : rowOpen [112014] 7 19491 3 5 [0] = true := by
  decide +kernel

theorem step_406_0 : step 0 [112014] 7 19491 3 5 5 [0] = some (8, 19491, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_406_1 : step 1 [112014] 7 19491 3 5 5 [0] = some (8, 299427, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_406_2 : step 2 [112014] 7 19491 3 5 5 [0] = some (8, 579363, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_406_3 : step 3 [112014] 7 19491 3 5 5 [0] = none := by
  decide +kernel

theorem step_406_4 : step 4 [112014] 7 19491 3 5 5 [0] = none := by
  decide +kernel

theorem step_406_5 : step 5 [112014] 7 19491 3 5 5 [0] = none := by
  decide +kernel

theorem shape_406 : search 184 [112014] 7 19491 3 5 5 9 [0] =
    (((((search 183 [112014] 8 19491 3 5 5 9 [0] ++ search 183 [112014] 8 299427 2 4 5 9 [0]) ++ search 183 [112014] 8 579363 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_406]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_406_0, step_406_1, step_406_2, step_406_3, step_406_4, step_406_5]

theorem empty_406 : search 184 [112014] 7 19491 3 5 5 9 [0] = [] := by
  rw [shape_406]
  rw [leaf_407, leaf_408, leaf_409]
  rfl
