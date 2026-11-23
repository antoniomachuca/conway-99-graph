import Conway.Z11Kernel
import Conway.Z11Kernel.L26
import Conway.Z11Kernel.E27
import Conway.Z11Kernel.L255
import Conway.Z11Kernel.E256
import Conway.Z11Kernel.L290
import Conway.Z11Kernel.L291

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_25 : rowOpen [112014] 2 3 11 25 [19] = true := by
  decide +kernel

theorem step_25_0 : step 0 [112014] 2 3 11 25 5 [19] = some (3, 3, 11, 25, 5, [19]) := by
  decide +kernel

theorem step_25_1 : step 1 [112014] 2 3 11 25 5 [19] = some (3, 39, 10, 24, 5, [16]) := by
  decide +kernel

theorem step_25_2 : step 2 [112014] 2 3 11 25 5 [19] = some (3, 75, 9, 21, 5, [13]) := by
  decide +kernel

theorem step_25_3 : step 3 [112014] 2 3 11 25 5 [19] = some (3, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_25_4 : step 4 [112014] 2 3 11 25 5 [19] = some (3, 147, 7, 9, 5, [7]) := by
  decide +kernel

theorem step_25_5 : step 5 [112014] 2 3 11 25 5 [19] = some (3, 183, 6, 0, 5, [4]) := by
  decide +kernel

theorem shape_25 : search 189 [112014] 2 3 11 25 5 9 [19] =
    (((((search 188 [112014] 3 3 11 25 5 9 [19] ++ search 188 [112014] 3 39 10 24 5 9 [16]) ++ search 188 [112014] 3 75 9 21 5 9 [13]) ++ search 188 [112014] 3 111 8 16 5 9 [10]) ++ search 188 [112014] 3 147 7 9 5 9 [7]) ++ search 188 [112014] 3 183 6 0 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_25]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_25_0, step_25_1, step_25_2, step_25_3, step_25_4, step_25_5]

theorem empty_25 : search 189 [112014] 2 3 11 25 5 9 [19] = [] := by
  rw [shape_25]
  rw [leaf_26, empty_27, leaf_255, empty_256, leaf_290, leaf_291]
  rfl
