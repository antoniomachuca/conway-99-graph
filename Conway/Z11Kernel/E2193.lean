import Conway.Z11Kernel
import Conway.Z11Kernel.E2194
import Conway.Z11Kernel.L2219
import Conway.Z11Kernel.E2220
import Conway.Z11Kernel.L2262

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2193 : rowOpen [336194] 5 2848 6 12 [4] = true := by
  decide +kernel

theorem step_2193_0 : step 0 [336194] 5 2848 6 12 5 [4] = some (6, 2848, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_2193_1 : step 1 [336194] 5 2848 6 12 5 [4] = some (6, 10624, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_2193_2 : step 2 [336194] 5 2848 6 12 5 [4] = some (6, 18400, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2193_3 : step 3 [336194] 5 2848 6 12 5 [4] = some (6, 26176, 3, 3, 5, [1]) := by
  decide +kernel

theorem step_2193_4 : step 4 [336194] 5 2848 6 12 5 [4] = none := by
  decide +kernel

theorem step_2193_5 : step 5 [336194] 5 2848 6 12 5 [4] = none := by
  decide +kernel

theorem shape_2193 : search 186 [336194] 5 2848 6 12 5 9 [4] =
    (((((search 185 [336194] 6 2848 6 12 5 9 [4] ++ search 185 [336194] 6 10624 5 11 5 9 [3]) ++ search 185 [336194] 6 18400 4 8 5 9 [2]) ++ search 185 [336194] 6 26176 3 3 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2193]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2193_0, step_2193_1, step_2193_2, step_2193_3, step_2193_4, step_2193_5]

theorem empty_2193 : search 186 [336194] 5 2848 6 12 5 9 [4] = [] := by
  rw [shape_2193]
  rw [empty_2194, leaf_2219, empty_2220, leaf_2262]
  rfl
