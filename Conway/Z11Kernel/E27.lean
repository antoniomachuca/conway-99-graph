import Conway.Z11Kernel
import Conway.Z11Kernel.E28
import Conway.Z11Kernel.E38
import Conway.Z11Kernel.E136
import Conway.Z11Kernel.E187
import Conway.Z11Kernel.E214

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_27 : rowOpen [112014] 3 39 10 24 [16] = true := by
  decide +kernel

theorem step_27_0 : step 0 [112014] 3 39 10 24 5 [16] = some (4, 39, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_27_1 : step 1 [112014] 3 39 10 24 5 [16] = some (4, 255, 9, 23, 5, [14]) := by
  decide +kernel

theorem step_27_2 : step 2 [112014] 3 39 10 24 5 [16] = some (4, 471, 8, 20, 5, [12]) := by
  decide +kernel

theorem step_27_3 : step 3 [112014] 3 39 10 24 5 [16] = some (4, 687, 7, 15, 5, [10]) := by
  decide +kernel

theorem step_27_4 : step 4 [112014] 3 39 10 24 5 [16] = some (4, 903, 6, 8, 5, [8]) := by
  decide +kernel

theorem step_27_5 : step 5 [112014] 3 39 10 24 5 [16] = none := by
  decide +kernel

theorem shape_27 : search 188 [112014] 3 39 10 24 5 9 [16] =
    (((((search 187 [112014] 4 39 10 24 5 9 [16] ++ search 187 [112014] 4 255 9 23 5 9 [14]) ++ search 187 [112014] 4 471 8 20 5 9 [12]) ++ search 187 [112014] 4 687 7 15 5 9 [10]) ++ search 187 [112014] 4 903 6 8 5 9 [8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_27]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_27_0, step_27_1, step_27_2, step_27_3, step_27_4, step_27_5]

theorem empty_27 : search 188 [112014] 3 39 10 24 5 9 [16] = [] := by
  rw [shape_27]
  rw [empty_28, empty_38, empty_136, empty_187, empty_214]
  rfl
