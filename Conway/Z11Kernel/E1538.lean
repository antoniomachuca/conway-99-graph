import Conway.Z11Kernel
import Conway.Z11Kernel.L1539
import Conway.Z11Kernel.E1540
import Conway.Z11Kernel.E1551
import Conway.Z11Kernel.L1555

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1538 : rowOpen [2015844] 6 9124 5 9 [5] = true := by
  decide +kernel

theorem step_1538_0 : step 0 [2015844] 6 9124 5 9 5 [5] = some (7, 9124, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_1538_1 : step 1 [2015844] 6 9124 5 9 5 [5] = some (7, 55780, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_1538_2 : step 2 [2015844] 6 9124 5 9 5 [5] = some (7, 102436, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1538_3 : step 3 [2015844] 6 9124 5 9 5 [5] = some (7, 149092, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_1538_4 : step 4 [2015844] 6 9124 5 9 5 [5] = none := by
  decide +kernel

theorem step_1538_5 : step 5 [2015844] 6 9124 5 9 5 [5] = none := by
  decide +kernel

theorem shape_1538 : search 185 [2015844] 6 9124 5 9 5 9 [5] =
    (((((search 184 [2015844] 7 9124 5 9 5 9 [5] ++ search 184 [2015844] 7 55780 4 8 5 9 [4]) ++ search 184 [2015844] 7 102436 3 5 5 9 [3]) ++ search 184 [2015844] 7 149092 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1538]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1538_0, step_1538_1, step_1538_2, step_1538_3, step_1538_4, step_1538_5]

theorem empty_1538 : search 185 [2015844] 6 9124 5 9 5 9 [5] = [] := by
  rw [shape_1538]
  rw [leaf_1539, empty_1540, empty_1551, leaf_1555]
  rfl
