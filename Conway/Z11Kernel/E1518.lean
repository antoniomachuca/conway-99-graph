import Conway.Z11Kernel
import Conway.Z11Kernel.L1519
import Conway.Z11Kernel.E1520
import Conway.Z11Kernel.L1528

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1518 : rowOpen [2015844] 7 56176 3 5 [3] = true := by
  decide +kernel

theorem step_1518_0 : step 0 [2015844] 7 56176 3 5 5 [3] = some (8, 56176, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1518_1 : step 1 [2015844] 7 56176 3 5 5 [3] = some (8, 336112, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_1518_2 : step 2 [2015844] 7 56176 3 5 5 [3] = some (8, 616048, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_1518_3 : step 3 [2015844] 7 56176 3 5 5 [3] = none := by
  decide +kernel

theorem step_1518_4 : step 4 [2015844] 7 56176 3 5 5 [3] = none := by
  decide +kernel

theorem step_1518_5 : step 5 [2015844] 7 56176 3 5 5 [3] = none := by
  decide +kernel

theorem shape_1518 : search 184 [2015844] 7 56176 3 5 5 9 [3] =
    (((((search 183 [2015844] 8 56176 3 5 5 9 [3] ++ search 183 [2015844] 8 336112 2 4 5 9 [2]) ++ search 183 [2015844] 8 616048 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1518]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1518_0, step_1518_1, step_1518_2, step_1518_3, step_1518_4, step_1518_5]

theorem empty_1518 : search 184 [2015844] 7 56176 3 5 5 9 [3] = [] := by
  rw [shape_1518]
  rw [leaf_1519, empty_1520, leaf_1528]
  rfl
