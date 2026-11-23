import Conway.Z11Kernel
import Conway.Z11Kernel.L2043
import Conway.Z11Kernel.L2044
import Conway.Z11Kernel.L2045
import Conway.Z11Kernel.L2046

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2042 : rowOpen [336194] 6 10804 5 9 [3] = true := by
  decide +kernel

theorem step_2042_0 : step 0 [336194] 6 10804 5 9 5 [3] = some (7, 10804, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2042_1 : step 1 [336194] 6 10804 5 9 5 [3] = some (7, 57460, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2042_2 : step 2 [336194] 6 10804 5 9 5 [3] = some (7, 104116, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2042_3 : step 3 [336194] 6 10804 5 9 5 [3] = some (7, 150772, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_2042_4 : step 4 [336194] 6 10804 5 9 5 [3] = none := by
  decide +kernel

theorem step_2042_5 : step 5 [336194] 6 10804 5 9 5 [3] = none := by
  decide +kernel

theorem shape_2042 : search 185 [336194] 6 10804 5 9 5 9 [3] =
    (((((search 184 [336194] 7 10804 5 9 5 9 [3] ++ search 184 [336194] 7 57460 4 8 5 9 [2]) ++ search 184 [336194] 7 104116 3 5 5 9 [1]) ++ search 184 [336194] 7 150772 2 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2042]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2042_0, step_2042_1, step_2042_2, step_2042_3, step_2042_4, step_2042_5]

theorem empty_2042 : search 185 [336194] 6 10804 5 9 5 9 [3] = [] := by
  rw [shape_2042]
  rw [leaf_2043, leaf_2044, leaf_2045, leaf_2046]
  rfl
