import Conway.Z11Kernel
import Conway.Z11Kernel.L2060
import Conway.Z11Kernel.L2061
import Conway.Z11Kernel.E2062
import Conway.Z11Kernel.L2087

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2059 : rowOpen [336194] 6 18184 5 9 [4] = true := by
  decide +kernel

theorem step_2059_0 : step 0 [336194] 6 18184 5 9 5 [4] = some (7, 18184, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_2059_1 : step 1 [336194] 6 18184 5 9 5 [4] = some (7, 64840, 4, 8, 5, [3]) := by
  decide +kernel

theorem step_2059_2 : step 2 [336194] 6 18184 5 9 5 [4] = some (7, 111496, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_2059_3 : step 3 [336194] 6 18184 5 9 5 [4] = some (7, 158152, 2, 0, 5, [1]) := by
  decide +kernel

theorem step_2059_4 : step 4 [336194] 6 18184 5 9 5 [4] = none := by
  decide +kernel

theorem step_2059_5 : step 5 [336194] 6 18184 5 9 5 [4] = none := by
  decide +kernel

theorem shape_2059 : search 185 [336194] 6 18184 5 9 5 9 [4] =
    (((((search 184 [336194] 7 18184 5 9 5 9 [4] ++ search 184 [336194] 7 64840 4 8 5 9 [3]) ++ search 184 [336194] 7 111496 3 5 5 9 [2]) ++ search 184 [336194] 7 158152 2 0 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2059]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2059_0, step_2059_1, step_2059_2, step_2059_3, step_2059_4, step_2059_5]

theorem empty_2059 : search 185 [336194] 6 18184 5 9 5 9 [4] = [] := by
  rw [shape_2059]
  rw [leaf_2060, leaf_2061, empty_2062, leaf_2087]
  rfl
