import Conway.Z11Kernel
import Conway.Z11Kernel.L304
import Conway.Z11Kernel.L305
import Conway.Z11Kernel.L306

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_303 : rowOpen [112014] 7 155571 3 5 [0] = true := by
  decide +kernel

theorem step_303_0 : step 0 [112014] 7 155571 3 5 5 [0] = some (8, 155571, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_303_1 : step 1 [112014] 7 155571 3 5 5 [0] = some (8, 435507, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_303_2 : step 2 [112014] 7 155571 3 5 5 [0] = some (8, 715443, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_303_3 : step 3 [112014] 7 155571 3 5 5 [0] = none := by
  decide +kernel

theorem step_303_4 : step 4 [112014] 7 155571 3 5 5 [0] = none := by
  decide +kernel

theorem step_303_5 : step 5 [112014] 7 155571 3 5 5 [0] = none := by
  decide +kernel

theorem shape_303 : search 184 [112014] 7 155571 3 5 5 9 [0] =
    (((((search 183 [112014] 8 155571 3 5 5 9 [0] ++ search 183 [112014] 8 435507 2 4 5 9 [0]) ++ search 183 [112014] 8 715443 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_303]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_303_0, step_303_1, step_303_2, step_303_3, step_303_4, step_303_5]

theorem empty_303 : search 184 [112014] 7 155571 3 5 5 9 [0] = [] := by
  rw [shape_303]
  rw [leaf_304, leaf_305, leaf_306]
  rfl
