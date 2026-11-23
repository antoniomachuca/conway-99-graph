import Conway.Z11Kernel
import Conway.Z11Kernel.L7131
import Conway.Z11Kernel.L7132
import Conway.Z11Kernel.E7133

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7130 : rowOpen [2015584] 7 117290 4 8 [4] = true := by
  decide +kernel

theorem step_7130_0 : step 0 [2015584] 7 117290 4 8 5 [4] = some (8, 117290, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7130_1 : step 1 [2015584] 7 117290 4 8 5 [4] = some (8, 397226, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_7130_2 : step 2 [2015584] 7 117290 4 8 5 [4] = some (8, 677162, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7130_3 : step 3 [2015584] 7 117290 4 8 5 [4] = none := by
  decide +kernel

theorem step_7130_4 : step 4 [2015584] 7 117290 4 8 5 [4] = none := by
  decide +kernel

theorem step_7130_5 : step 5 [2015584] 7 117290 4 8 5 [4] = none := by
  decide +kernel

theorem shape_7130 : search 184 [2015584] 7 117290 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 117290 4 8 5 9 [4] ++ search 183 [2015584] 8 397226 3 7 5 9 [3]) ++ search 183 [2015584] 8 677162 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7130]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7130_0, step_7130_1, step_7130_2, step_7130_3, step_7130_4, step_7130_5]

theorem empty_7130 : search 184 [2015584] 7 117290 4 8 5 9 [4] = [] := by
  rw [shape_7130]
  rw [leaf_7131, leaf_7132, empty_7133]
  rfl
