import Conway.Z11Kernel
import Conway.Z11Kernel.L7363
import Conway.Z11Kernel.E7364
import Conway.Z11Kernel.L7420
import Conway.Z11Kernel.E7421

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7362 : rowOpen [2015584] 7 71930 4 10 [4] = true := by
  decide +kernel

theorem step_7362_0 : step 0 [2015584] 7 71930 4 10 5 [4] = some (8, 71930, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_7362_1 : step 1 [2015584] 7 71930 4 10 5 [4] = some (8, 351866, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7362_2 : step 2 [2015584] 7 71930 4 10 5 [4] = some (8, 631802, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_7362_3 : step 3 [2015584] 7 71930 4 10 5 [4] = some (8, 911738, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_7362_4 : step 4 [2015584] 7 71930 4 10 5 [4] = none := by
  decide +kernel

theorem step_7362_5 : step 5 [2015584] 7 71930 4 10 5 [4] = none := by
  decide +kernel

theorem shape_7362 : search 184 [2015584] 7 71930 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 71930 4 10 5 9 [4] ++ search 183 [2015584] 8 351866 3 9 5 9 [3]) ++ search 183 [2015584] 8 631802 2 6 5 9 [2]) ++ search 183 [2015584] 8 911738 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7362]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7362_0, step_7362_1, step_7362_2, step_7362_3, step_7362_4, step_7362_5]

theorem empty_7362 : search 184 [2015584] 7 71930 4 10 5 9 [4] = [] := by
  rw [shape_7362]
  rw [leaf_7363, empty_7364, leaf_7420, empty_7421]
  rfl
