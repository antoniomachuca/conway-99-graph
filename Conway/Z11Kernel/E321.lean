import Conway.Z11Kernel
import Conway.Z11Kernel.E322
import Conway.Z11Kernel.L331
import Conway.Z11Kernel.L332
import Conway.Z11Kernel.E333

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_321 : rowOpen [112014] 7 110211 3 9 [0] = true := by
  decide +kernel

theorem step_321_0 : step 0 [112014] 7 110211 3 9 5 [0] = some (8, 110211, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_321_1 : step 1 [112014] 7 110211 3 9 5 [0] = some (8, 390147, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_321_2 : step 2 [112014] 7 110211 3 9 5 [0] = some (8, 670083, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_321_3 : step 3 [112014] 7 110211 3 9 5 [0] = some (8, 950019, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_321_4 : step 4 [112014] 7 110211 3 9 5 [0] = none := by
  decide +kernel

theorem step_321_5 : step 5 [112014] 7 110211 3 9 5 [0] = none := by
  decide +kernel

theorem shape_321 : search 184 [112014] 7 110211 3 9 5 9 [0] =
    (((((search 183 [112014] 8 110211 3 9 5 9 [0] ++ search 183 [112014] 8 390147 2 8 5 9 [0]) ++ search 183 [112014] 8 670083 1 5 5 9 [0]) ++ search 183 [112014] 8 950019 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_321]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_321_0, step_321_1, step_321_2, step_321_3, step_321_4, step_321_5]

theorem empty_321 : search 184 [112014] 7 110211 3 9 5 9 [0] = [] := by
  rw [shape_321]
  rw [empty_322, leaf_331, leaf_332, empty_333]
  rfl
