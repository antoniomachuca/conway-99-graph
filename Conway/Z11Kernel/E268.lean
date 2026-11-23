import Conway.Z11Kernel
import Conway.Z11Kernel.L269
import Conway.Z11Kernel.L270
import Conway.Z11Kernel.L271
import Conway.Z11Kernel.L272

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_268 : rowOpen [112014] 5 327 7 15 [8] = true := by
  decide +kernel

theorem step_268_0 : step 0 [112014] 5 327 7 15 5 [8] = some (6, 327, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_268_1 : step 1 [112014] 5 327 7 15 5 [8] = some (6, 8103, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_268_2 : step 2 [112014] 5 327 7 15 5 [8] = some (6, 15879, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_268_3 : step 3 [112014] 5 327 7 15 5 [8] = some (6, 23655, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_268_4 : step 4 [112014] 5 327 7 15 5 [8] = none := by
  decide +kernel

theorem step_268_5 : step 5 [112014] 5 327 7 15 5 [8] = none := by
  decide +kernel

theorem shape_268 : search 186 [112014] 5 327 7 15 5 9 [8] =
    (((((search 185 [112014] 6 327 7 15 5 9 [8] ++ search 185 [112014] 6 8103 6 14 5 9 [6]) ++ search 185 [112014] 6 15879 5 11 5 9 [4]) ++ search 185 [112014] 6 23655 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_268]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_268_0, step_268_1, step_268_2, step_268_3, step_268_4, step_268_5]

theorem empty_268 : search 186 [112014] 5 327 7 15 5 9 [8] = [] := by
  rw [shape_268]
  rw [leaf_269, leaf_270, leaf_271, leaf_272]
  rfl
