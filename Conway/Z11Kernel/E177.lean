import Conway.Z11Kernel
import Conway.Z11Kernel.L178
import Conway.Z11Kernel.E179

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_177 : rowOpen [112014] 7 60087 2 2 [0] = true := by
  decide +kernel

theorem step_177_0 : step 0 [112014] 7 60087 2 2 5 [0] = some (8, 60087, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_177_1 : step 1 [112014] 7 60087 2 2 5 [0] = some (8, 340023, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_177_2 : step 2 [112014] 7 60087 2 2 5 [0] = none := by
  decide +kernel

theorem step_177_3 : step 3 [112014] 7 60087 2 2 5 [0] = none := by
  decide +kernel

theorem step_177_4 : step 4 [112014] 7 60087 2 2 5 [0] = none := by
  decide +kernel

theorem step_177_5 : step 5 [112014] 7 60087 2 2 5 [0] = none := by
  decide +kernel

theorem shape_177 : search 184 [112014] 7 60087 2 2 5 9 [0] =
    (((((search 183 [112014] 8 60087 2 2 5 9 [0] ++ search 183 [112014] 8 340023 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_177]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_177_0, step_177_1, step_177_2, step_177_3, step_177_4, step_177_5]

theorem empty_177 : search 184 [112014] 7 60087 2 2 5 9 [0] = [] := by
  rw [shape_177]
  rw [leaf_178, empty_179]
  rfl
