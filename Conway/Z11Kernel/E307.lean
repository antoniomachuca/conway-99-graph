import Conway.Z11Kernel
import Conway.Z11Kernel.L308
import Conway.Z11Kernel.L309
import Conway.Z11Kernel.E310

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_307 : rowOpen [112014] 6 23379 5 9 [4] = true := by
  decide +kernel

theorem step_307_0 : step 0 [112014] 6 23379 5 9 5 [4] = some (7, 23379, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_307_1 : step 1 [112014] 6 23379 5 9 5 [4] = some (7, 70035, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_307_2 : step 2 [112014] 6 23379 5 9 5 [4] = some (7, 116691, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_307_3 : step 3 [112014] 6 23379 5 9 5 [4] = none := by
  decide +kernel

theorem step_307_4 : step 4 [112014] 6 23379 5 9 5 [4] = none := by
  decide +kernel

theorem step_307_5 : step 5 [112014] 6 23379 5 9 5 [4] = none := by
  decide +kernel

theorem shape_307 : search 185 [112014] 6 23379 5 9 5 9 [4] =
    (((((search 184 [112014] 7 23379 5 9 5 9 [4] ++ search 184 [112014] 7 70035 4 8 5 9 [2]) ++ search 184 [112014] 7 116691 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_307]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_307_0, step_307_1, step_307_2, step_307_3, step_307_4, step_307_5]

theorem empty_307 : search 185 [112014] 6 23379 5 9 5 9 [4] = [] := by
  rw [shape_307]
  rw [leaf_308, leaf_309, empty_310]
  rfl
