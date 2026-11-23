import Conway.Z11Kernel
import Conway.Z11Kernel.L616
import Conway.Z11Kernel.L617
import Conway.Z11Kernel.L618

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_615 : rowOpen [112014] 7 3291 3 5 [0] = true := by
  decide +kernel

theorem step_615_0 : step 0 [112014] 7 3291 3 5 5 [0] = some (8, 3291, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_615_1 : step 1 [112014] 7 3291 3 5 5 [0] = some (8, 283227, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_615_2 : step 2 [112014] 7 3291 3 5 5 [0] = some (8, 563163, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_615_3 : step 3 [112014] 7 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_615_4 : step 4 [112014] 7 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_615_5 : step 5 [112014] 7 3291 3 5 5 [0] = none := by
  decide +kernel

theorem shape_615 : search 184 [112014] 7 3291 3 5 5 9 [0] =
    (((((search 183 [112014] 8 3291 3 5 5 9 [0] ++ search 183 [112014] 8 283227 2 4 5 9 [0]) ++ search 183 [112014] 8 563163 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_615]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_615_0, step_615_1, step_615_2, step_615_3, step_615_4, step_615_5]

theorem empty_615 : search 184 [112014] 7 3291 3 5 5 9 [0] = [] := by
  rw [shape_615]
  rw [leaf_616, leaf_617, leaf_618]
  rfl
