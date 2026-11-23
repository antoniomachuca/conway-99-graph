import Conway.Z11Kernel
import Conway.Z11Kernel.L609
import Conway.Z11Kernel.L610
import Conway.Z11Kernel.L611

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_608 : rowOpen [112014] 7 16251 3 5 [0] = true := by
  decide +kernel

theorem step_608_0 : step 0 [112014] 7 16251 3 5 5 [0] = some (8, 16251, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_608_1 : step 1 [112014] 7 16251 3 5 5 [0] = some (8, 296187, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_608_2 : step 2 [112014] 7 16251 3 5 5 [0] = some (8, 576123, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_608_3 : step 3 [112014] 7 16251 3 5 5 [0] = none := by
  decide +kernel

theorem step_608_4 : step 4 [112014] 7 16251 3 5 5 [0] = none := by
  decide +kernel

theorem step_608_5 : step 5 [112014] 7 16251 3 5 5 [0] = none := by
  decide +kernel

theorem shape_608 : search 184 [112014] 7 16251 3 5 5 9 [0] =
    (((((search 183 [112014] 8 16251 3 5 5 9 [0] ++ search 183 [112014] 8 296187 2 4 5 9 [0]) ++ search 183 [112014] 8 576123 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_608]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_608_0, step_608_1, step_608_2, step_608_3, step_608_4, step_608_5]

theorem empty_608 : search 184 [112014] 7 16251 3 5 5 9 [0] = [] := by
  rw [shape_608]
  rw [leaf_609, leaf_610, leaf_611]
  rfl
