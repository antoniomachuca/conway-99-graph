import Conway.Z11Kernel
import Conway.Z11Kernel.L206
import Conway.Z11Kernel.L207
import Conway.Z11Kernel.L208
import Conway.Z11Kernel.L209

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_205 : rowOpen [112014] 5 3279 5 11 [6] = true := by
  decide +kernel

theorem step_205_0 : step 0 [112014] 5 3279 5 11 5 [6] = some (6, 3279, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_205_1 : step 1 [112014] 5 3279 5 11 5 [6] = some (6, 11055, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_205_2 : step 2 [112014] 5 3279 5 11 5 [6] = some (6, 18831, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_205_3 : step 3 [112014] 5 3279 5 11 5 [6] = some (6, 26607, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_205_4 : step 4 [112014] 5 3279 5 11 5 [6] = none := by
  decide +kernel

theorem step_205_5 : step 5 [112014] 5 3279 5 11 5 [6] = none := by
  decide +kernel

theorem shape_205 : search 186 [112014] 5 3279 5 11 5 9 [6] =
    (((((search 185 [112014] 6 3279 5 11 5 9 [6] ++ search 185 [112014] 6 11055 4 10 5 9 [4]) ++ search 185 [112014] 6 18831 3 7 5 9 [2]) ++ search 185 [112014] 6 26607 2 2 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_205]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_205_0, step_205_1, step_205_2, step_205_3, step_205_4, step_205_5]

theorem empty_205 : search 186 [112014] 5 3279 5 11 5 9 [6] = [] := by
  rw [shape_205]
  rw [leaf_206, leaf_207, leaf_208, leaf_209]
  rfl
