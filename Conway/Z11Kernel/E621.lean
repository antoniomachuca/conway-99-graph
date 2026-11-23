import Conway.Z11Kernel
import Conway.Z11Kernel.L622
import Conway.Z11Kernel.L623
import Conway.Z11Kernel.L624

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_621 : rowOpen [112014] 3 123 6 10 [4] = true := by
  decide +kernel

theorem step_621_0 : step 0 [112014] 3 123 6 10 5 [4] = some (4, 123, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_621_1 : step 1 [112014] 3 123 6 10 5 [4] = some (4, 339, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_621_2 : step 2 [112014] 3 123 6 10 5 [4] = some (4, 555, 4, 6, 5, [0]) := by
  decide +kernel

theorem step_621_3 : step 3 [112014] 3 123 6 10 5 [4] = none := by
  decide +kernel

theorem step_621_4 : step 4 [112014] 3 123 6 10 5 [4] = none := by
  decide +kernel

theorem step_621_5 : step 5 [112014] 3 123 6 10 5 [4] = none := by
  decide +kernel

theorem shape_621 : search 188 [112014] 3 123 6 10 5 9 [4] =
    (((((search 187 [112014] 4 123 6 10 5 9 [4] ++ search 187 [112014] 4 339 5 9 5 9 [2]) ++ search 187 [112014] 4 555 4 6 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_621]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_621_0, step_621_1, step_621_2, step_621_3, step_621_4, step_621_5]

theorem empty_621 : search 188 [112014] 3 123 6 10 5 9 [4] = [] := by
  rw [shape_621]
  rw [leaf_622, leaf_623, leaf_624]
  rfl
