import Conway.Z11Kernel
import Conway.Z11Kernel.L280
import Conway.Z11Kernel.L281

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_279 : rowOpen [112014] 5 4215 4 6 [2] = true := by
  decide +kernel

theorem step_279_0 : step 0 [112014] 5 4215 4 6 5 [2] = some (6, 4215, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_279_1 : step 1 [112014] 5 4215 4 6 5 [2] = some (6, 11991, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_279_2 : step 2 [112014] 5 4215 4 6 5 [2] = none := by
  decide +kernel

theorem step_279_3 : step 3 [112014] 5 4215 4 6 5 [2] = none := by
  decide +kernel

theorem step_279_4 : step 4 [112014] 5 4215 4 6 5 [2] = none := by
  decide +kernel

theorem step_279_5 : step 5 [112014] 5 4215 4 6 5 [2] = none := by
  decide +kernel

theorem shape_279 : search 186 [112014] 5 4215 4 6 5 9 [2] =
    (((((search 185 [112014] 6 4215 4 6 5 9 [2] ++ search 185 [112014] 6 11991 3 5 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_279]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_279_0, step_279_1, step_279_2, step_279_3, step_279_4, step_279_5]

theorem empty_279 : search 186 [112014] 5 4215 4 6 5 9 [2] = [] := by
  rw [shape_279]
  rw [leaf_280, leaf_281]
  rfl
