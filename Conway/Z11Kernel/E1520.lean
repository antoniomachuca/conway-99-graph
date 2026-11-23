import Conway.Z11Kernel
import Conway.Z11Kernel.L1521
import Conway.Z11Kernel.L1522
import Conway.Z11Kernel.E1523

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1520 : rowOpen [2015844] 8 336112 2 4 [2] = true := by
  decide +kernel

theorem step_1520_0 : step 0 [2015844] 8 336112 2 4 5 [2] = some (9, 336112, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_1520_1 : step 1 [2015844] 8 336112 2 4 5 [2] = some (9, 2015728, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_1520_2 : step 2 [2015844] 8 336112 2 4 5 [2] = some (9, 3695344, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1520_3 : step 3 [2015844] 8 336112 2 4 5 [2] = none := by
  decide +kernel

theorem step_1520_4 : step 4 [2015844] 8 336112 2 4 5 [2] = none := by
  decide +kernel

theorem step_1520_5 : step 5 [2015844] 8 336112 2 4 5 [2] = none := by
  decide +kernel

theorem shape_1520 : search 183 [2015844] 8 336112 2 4 5 9 [2] =
    (((((search 182 [2015844] 9 336112 2 4 5 9 [2] ++ search 182 [2015844] 9 2015728 1 3 5 9 [1]) ++ search 182 [2015844] 9 3695344 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1520]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1520_0, step_1520_1, step_1520_2, step_1520_3, step_1520_4, step_1520_5]

theorem empty_1520 : search 183 [2015844] 8 336112 2 4 5 9 [2] = [] := by
  rw [shape_1520]
  rw [leaf_1521, leaf_1522, empty_1523]
  rfl
