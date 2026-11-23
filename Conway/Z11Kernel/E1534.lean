import Conway.Z11Kernel
import Conway.Z11Kernel.L1535
import Conway.Z11Kernel.E1536
import Conway.Z11Kernel.E1564
import Conway.Z11Kernel.L1574

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1534 : rowOpen [2015844] 4 52 7 11 [7] = true := by
  decide +kernel

theorem step_1534_0 : step 0 [2015844] 4 52 7 11 5 [7] = some (5, 52, 7, 11, 5, [7]) := by
  decide +kernel

theorem step_1534_1 : step 1 [2015844] 4 52 7 11 5 [7] = some (5, 1348, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1534_2 : step 2 [2015844] 4 52 7 11 5 [7] = some (5, 2644, 5, 7, 5, [5]) := by
  decide +kernel

theorem step_1534_3 : step 3 [2015844] 4 52 7 11 5 [7] = some (5, 3940, 4, 2, 5, [4]) := by
  decide +kernel

theorem step_1534_4 : step 4 [2015844] 4 52 7 11 5 [7] = none := by
  decide +kernel

theorem step_1534_5 : step 5 [2015844] 4 52 7 11 5 [7] = none := by
  decide +kernel

theorem shape_1534 : search 187 [2015844] 4 52 7 11 5 9 [7] =
    (((((search 186 [2015844] 5 52 7 11 5 9 [7] ++ search 186 [2015844] 5 1348 6 10 5 9 [6]) ++ search 186 [2015844] 5 2644 5 7 5 9 [5]) ++ search 186 [2015844] 5 3940 4 2 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1534]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1534_0, step_1534_1, step_1534_2, step_1534_3, step_1534_4, step_1534_5]

theorem empty_1534 : search 187 [2015844] 4 52 7 11 5 9 [7] = [] := by
  rw [shape_1534]
  rw [leaf_1535, empty_1536, empty_1564, leaf_1574]
  rfl
