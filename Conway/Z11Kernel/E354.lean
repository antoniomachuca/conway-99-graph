import Conway.Z11Kernel
import Conway.Z11Kernel.L355
import Conway.Z11Kernel.L356
import Conway.Z11Kernel.L357
import Conway.Z11Kernel.E358

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_354 : rowOpen [112014] 8 103731 3 9 [0] = true := by
  decide +kernel

theorem step_354_0 : step 0 [112014] 8 103731 3 9 5 [0] = some (9, 103731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_354_1 : step 1 [112014] 8 103731 3 9 5 [0] = some (9, 1783347, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_354_2 : step 2 [112014] 8 103731 3 9 5 [0] = some (9, 3462963, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_354_3 : step 3 [112014] 8 103731 3 9 5 [0] = some (9, 5142579, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_354_4 : step 4 [112014] 8 103731 3 9 5 [0] = none := by
  decide +kernel

theorem step_354_5 : step 5 [112014] 8 103731 3 9 5 [0] = none := by
  decide +kernel

theorem shape_354 : search 183 [112014] 8 103731 3 9 5 9 [0] =
    (((((search 182 [112014] 9 103731 3 9 5 9 [0] ++ search 182 [112014] 9 1783347 2 8 5 9 [0]) ++ search 182 [112014] 9 3462963 1 5 5 9 [0]) ++ search 182 [112014] 9 5142579 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_354]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_354_0, step_354_1, step_354_2, step_354_3, step_354_4, step_354_5]

theorem empty_354 : search 183 [112014] 8 103731 3 9 5 9 [0] = [] := by
  rw [shape_354]
  rw [leaf_355, leaf_356, leaf_357, empty_358]
  rfl
