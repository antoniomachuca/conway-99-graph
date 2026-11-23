import Conway.Z11Kernel
import Conway.Z11Kernel.L2195
import Conway.Z11Kernel.L2196
import Conway.Z11Kernel.E2197
import Conway.Z11Kernel.L2218

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2194 : rowOpen [336194] 6 2848 6 12 [4] = true := by
  decide +kernel

theorem step_2194_0 : step 0 [336194] 6 2848 6 12 5 [4] = some (7, 2848, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_2194_1 : step 1 [336194] 6 2848 6 12 5 [4] = some (7, 49504, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_2194_2 : step 2 [336194] 6 2848 6 12 5 [4] = some (7, 96160, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2194_3 : step 3 [336194] 6 2848 6 12 5 [4] = some (7, 142816, 3, 3, 5, [1]) := by
  decide +kernel

theorem step_2194_4 : step 4 [336194] 6 2848 6 12 5 [4] = none := by
  decide +kernel

theorem step_2194_5 : step 5 [336194] 6 2848 6 12 5 [4] = none := by
  decide +kernel

theorem shape_2194 : search 185 [336194] 6 2848 6 12 5 9 [4] =
    (((((search 184 [336194] 7 2848 6 12 5 9 [4] ++ search 184 [336194] 7 49504 5 11 5 9 [3]) ++ search 184 [336194] 7 96160 4 8 5 9 [2]) ++ search 184 [336194] 7 142816 3 3 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2194]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2194_0, step_2194_1, step_2194_2, step_2194_3, step_2194_4, step_2194_5]

theorem empty_2194 : search 185 [336194] 6 2848 6 12 5 9 [4] = [] := by
  rw [shape_2194]
  rw [leaf_2195, leaf_2196, empty_2197, leaf_2218]
  rfl
