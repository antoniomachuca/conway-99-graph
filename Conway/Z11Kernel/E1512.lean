import Conway.Z11Kernel
import Conway.Z11Kernel.L1513
import Conway.Z11Kernel.E1514
import Conway.Z11Kernel.L1531

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1512 : rowOpen [2015844] 4 448 6 8 [6] = true := by
  decide +kernel

theorem step_1512_0 : step 0 [2015844] 4 448 6 8 5 [6] = some (5, 448, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1512_1 : step 1 [2015844] 4 448 6 8 5 [6] = some (5, 1744, 5, 7, 5, [5]) := by
  decide +kernel

theorem step_1512_2 : step 2 [2015844] 4 448 6 8 5 [6] = some (5, 3040, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_1512_3 : step 3 [2015844] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem step_1512_4 : step 4 [2015844] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem step_1512_5 : step 5 [2015844] 4 448 6 8 5 [6] = none := by
  decide +kernel

theorem shape_1512 : search 187 [2015844] 4 448 6 8 5 9 [6] =
    (((((search 186 [2015844] 5 448 6 8 5 9 [6] ++ search 186 [2015844] 5 1744 5 7 5 9 [5]) ++ search 186 [2015844] 5 3040 4 4 5 9 [4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1512]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1512_0, step_1512_1, step_1512_2, step_1512_3, step_1512_4, step_1512_5]

theorem empty_1512 : search 187 [2015844] 4 448 6 8 5 9 [6] = [] := by
  rw [shape_1512]
  rw [leaf_1513, empty_1514, leaf_1531]
  rfl
