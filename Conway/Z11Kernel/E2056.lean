import Conway.Z11Kernel
import Conway.Z11Kernel.L2057
import Conway.Z11Kernel.L2058
import Conway.Z11Kernel.E2059
import Conway.Z11Kernel.L2088

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2056 : rowOpen [336194] 5 2632 7 13 [6] = true := by
  decide +kernel

theorem step_2056_0 : step 0 [336194] 5 2632 7 13 5 [6] = some (6, 2632, 7, 13, 5, [6]) := by
  decide +kernel

theorem step_2056_1 : step 1 [336194] 5 2632 7 13 5 [6] = some (6, 10408, 6, 12, 5, [5]) := by
  decide +kernel

theorem step_2056_2 : step 2 [336194] 5 2632 7 13 5 [6] = some (6, 18184, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_2056_3 : step 3 [336194] 5 2632 7 13 5 [6] = some (6, 25960, 4, 4, 5, [3]) := by
  decide +kernel

theorem step_2056_4 : step 4 [336194] 5 2632 7 13 5 [6] = none := by
  decide +kernel

theorem step_2056_5 : step 5 [336194] 5 2632 7 13 5 [6] = none := by
  decide +kernel

theorem shape_2056 : search 186 [336194] 5 2632 7 13 5 9 [6] =
    (((((search 185 [336194] 6 2632 7 13 5 9 [6] ++ search 185 [336194] 6 10408 6 12 5 9 [5]) ++ search 185 [336194] 6 18184 5 9 5 9 [4]) ++ search 185 [336194] 6 25960 4 4 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2056]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2056_0, step_2056_1, step_2056_2, step_2056_3, step_2056_4, step_2056_5]

theorem empty_2056 : search 186 [336194] 5 2632 7 13 5 9 [6] = [] := by
  rw [shape_2056]
  rw [leaf_2057, leaf_2058, empty_2059, leaf_2088]
  rfl
