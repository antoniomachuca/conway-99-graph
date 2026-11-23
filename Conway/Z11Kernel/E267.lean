import Conway.Z11Kernel
import Conway.Z11Kernel.E268
import Conway.Z11Kernel.E273
import Conway.Z11Kernel.L278
import Conway.Z11Kernel.E279

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_267 : rowOpen [112014] 4 327 7 15 [8] = true := by
  decide +kernel

theorem step_267_0 : step 0 [112014] 4 327 7 15 5 [8] = some (5, 327, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_267_1 : step 1 [112014] 4 327 7 15 5 [8] = some (5, 1623, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_267_2 : step 2 [112014] 4 327 7 15 5 [8] = some (5, 2919, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_267_3 : step 3 [112014] 4 327 7 15 5 [8] = some (5, 4215, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_267_4 : step 4 [112014] 4 327 7 15 5 [8] = none := by
  decide +kernel

theorem step_267_5 : step 5 [112014] 4 327 7 15 5 [8] = none := by
  decide +kernel

theorem shape_267 : search 187 [112014] 4 327 7 15 5 9 [8] =
    (((((search 186 [112014] 5 327 7 15 5 9 [8] ++ search 186 [112014] 5 1623 6 14 5 9 [6]) ++ search 186 [112014] 5 2919 5 11 5 9 [4]) ++ search 186 [112014] 5 4215 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_267]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_267_0, step_267_1, step_267_2, step_267_3, step_267_4, step_267_5]

theorem empty_267 : search 187 [112014] 4 327 7 15 5 9 [8] = [] := by
  rw [shape_267]
  rw [empty_268, empty_273, leaf_278, empty_279]
  rfl
