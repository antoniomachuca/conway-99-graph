import Conway.Z11Kernel
import Conway.Z11Kernel.L1510
import Conway.Z11Kernel.L1511
import Conway.Z11Kernel.E1512
import Conway.Z11Kernel.L1532

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1509 : rowOpen [2015844] 3 16 8 12 [10] = true := by
  decide +kernel

theorem step_1509_0 : step 0 [2015844] 3 16 8 12 5 [10] = some (4, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_1509_1 : step 1 [2015844] 3 16 8 12 5 [10] = some (4, 232, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1509_2 : step 2 [2015844] 3 16 8 12 5 [10] = some (4, 448, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1509_3 : step 3 [2015844] 3 16 8 12 5 [10] = some (4, 664, 5, 3, 5, [4]) := by
  decide +kernel

theorem step_1509_4 : step 4 [2015844] 3 16 8 12 5 [10] = none := by
  decide +kernel

theorem step_1509_5 : step 5 [2015844] 3 16 8 12 5 [10] = none := by
  decide +kernel

theorem shape_1509 : search 188 [2015844] 3 16 8 12 5 9 [10] =
    (((((search 187 [2015844] 4 16 8 12 5 9 [10] ++ search 187 [2015844] 4 232 7 11 5 9 [8]) ++ search 187 [2015844] 4 448 6 8 5 9 [6]) ++ search 187 [2015844] 4 664 5 3 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1509]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1509_0, step_1509_1, step_1509_2, step_1509_3, step_1509_4, step_1509_5]

theorem empty_1509 : search 188 [2015844] 3 16 8 12 5 9 [10] = [] := by
  rw [shape_1509]
  rw [leaf_1510, leaf_1511, empty_1512, leaf_1532]
  rfl
