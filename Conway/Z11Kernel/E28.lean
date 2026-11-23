import Conway.Z11Kernel
import Conway.Z11Kernel.L29
import Conway.Z11Kernel.L30
import Conway.Z11Kernel.L31
import Conway.Z11Kernel.E32
import Conway.Z11Kernel.L37

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_28 : rowOpen [112014] 4 39 10 24 [16] = true := by
  decide +kernel

theorem step_28_0 : step 0 [112014] 4 39 10 24 5 [16] = some (5, 39, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_28_1 : step 1 [112014] 4 39 10 24 5 [16] = some (5, 1335, 9, 23, 5, [14]) := by
  decide +kernel

theorem step_28_2 : step 2 [112014] 4 39 10 24 5 [16] = some (5, 2631, 8, 20, 5, [12]) := by
  decide +kernel

theorem step_28_3 : step 3 [112014] 4 39 10 24 5 [16] = some (5, 3927, 7, 15, 5, [10]) := by
  decide +kernel

theorem step_28_4 : step 4 [112014] 4 39 10 24 5 [16] = some (5, 5223, 6, 8, 5, [8]) := by
  decide +kernel

theorem step_28_5 : step 5 [112014] 4 39 10 24 5 [16] = none := by
  decide +kernel

theorem shape_28 : search 187 [112014] 4 39 10 24 5 9 [16] =
    (((((search 186 [112014] 5 39 10 24 5 9 [16] ++ search 186 [112014] 5 1335 9 23 5 9 [14]) ++ search 186 [112014] 5 2631 8 20 5 9 [12]) ++ search 186 [112014] 5 3927 7 15 5 9 [10]) ++ search 186 [112014] 5 5223 6 8 5 9 [8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_28]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_28_0, step_28_1, step_28_2, step_28_3, step_28_4, step_28_5]

theorem empty_28 : search 187 [112014] 4 39 10 24 5 9 [16] = [] := by
  rw [shape_28]
  rw [leaf_29, leaf_30, leaf_31, empty_32, leaf_37]
  rfl
