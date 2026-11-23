import Conway.Z11Kernel
import Conway.Z11Kernel.L323
import Conway.Z11Kernel.L324
import Conway.Z11Kernel.L325
import Conway.Z11Kernel.E326

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_322 : rowOpen [112014] 8 110211 3 9 [0] = true := by
  decide +kernel

theorem step_322_0 : step 0 [112014] 8 110211 3 9 5 [0] = some (9, 110211, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_322_1 : step 1 [112014] 8 110211 3 9 5 [0] = some (9, 1789827, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_322_2 : step 2 [112014] 8 110211 3 9 5 [0] = some (9, 3469443, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_322_3 : step 3 [112014] 8 110211 3 9 5 [0] = some (9, 5149059, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_322_4 : step 4 [112014] 8 110211 3 9 5 [0] = none := by
  decide +kernel

theorem step_322_5 : step 5 [112014] 8 110211 3 9 5 [0] = none := by
  decide +kernel

theorem shape_322 : search 183 [112014] 8 110211 3 9 5 9 [0] =
    (((((search 182 [112014] 9 110211 3 9 5 9 [0] ++ search 182 [112014] 9 1789827 2 8 5 9 [0]) ++ search 182 [112014] 9 3469443 1 5 5 9 [0]) ++ search 182 [112014] 9 5149059 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_322]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_322_0, step_322_1, step_322_2, step_322_3, step_322_4, step_322_5]

theorem empty_322 : search 183 [112014] 8 110211 3 9 5 9 [0] = [] := by
  rw [shape_322]
  rw [leaf_323, leaf_324, leaf_325, empty_326]
  rfl
