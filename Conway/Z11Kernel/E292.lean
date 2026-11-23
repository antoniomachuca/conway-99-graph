import Conway.Z11Kernel
import Conway.Z11Kernel.L293
import Conway.Z11Kernel.E294
import Conway.Z11Kernel.L620
import Conway.Z11Kernel.E621
import Conway.Z11Kernel.L625

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_292 : rowOpen [112014] 2 15 9 19 [13] = true := by
  decide +kernel

theorem step_292_0 : step 0 [112014] 2 15 9 19 5 [13] = some (3, 15, 9, 19, 5, [13]) := by
  decide +kernel

theorem step_292_1 : step 1 [112014] 2 15 9 19 5 [13] = some (3, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_292_2 : step 2 [112014] 2 15 9 19 5 [13] = some (3, 87, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_292_3 : step 3 [112014] 2 15 9 19 5 [13] = some (3, 123, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_292_4 : step 4 [112014] 2 15 9 19 5 [13] = some (3, 159, 5, 3, 5, [1]) := by
  decide +kernel

theorem step_292_5 : step 5 [112014] 2 15 9 19 5 [13] = none := by
  decide +kernel

theorem shape_292 : search 189 [112014] 2 15 9 19 5 9 [13] =
    (((((search 188 [112014] 3 15 9 19 5 9 [13] ++ search 188 [112014] 3 51 8 18 5 9 [10]) ++ search 188 [112014] 3 87 7 15 5 9 [7]) ++ search 188 [112014] 3 123 6 10 5 9 [4]) ++ search 188 [112014] 3 159 5 3 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_292]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_292_0, step_292_1, step_292_2, step_292_3, step_292_4, step_292_5]

theorem empty_292 : search 189 [112014] 2 15 9 19 5 9 [13] = [] := by
  rw [shape_292]
  rw [leaf_293, empty_294, leaf_620, empty_621, leaf_625]
  rfl
