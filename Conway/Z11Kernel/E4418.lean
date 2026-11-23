import Conway.Z11Kernel
import Conway.Z11Kernel.L4419
import Conway.Z11Kernel.L4420
import Conway.Z11Kernel.E4421

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4418 : rowOpen [2015584] 7 163730 4 8 [4] = true := by
  decide +kernel

theorem step_4418_0 : step 0 [2015584] 7 163730 4 8 5 [4] = some (8, 163730, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4418_1 : step 1 [2015584] 7 163730 4 8 5 [4] = some (8, 443666, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_4418_2 : step 2 [2015584] 7 163730 4 8 5 [4] = some (8, 723602, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4418_3 : step 3 [2015584] 7 163730 4 8 5 [4] = none := by
  decide +kernel

theorem step_4418_4 : step 4 [2015584] 7 163730 4 8 5 [4] = none := by
  decide +kernel

theorem step_4418_5 : step 5 [2015584] 7 163730 4 8 5 [4] = none := by
  decide +kernel

theorem shape_4418 : search 184 [2015584] 7 163730 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 163730 4 8 5 9 [4] ++ search 183 [2015584] 8 443666 3 7 5 9 [3]) ++ search 183 [2015584] 8 723602 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4418]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4418_0, step_4418_1, step_4418_2, step_4418_3, step_4418_4, step_4418_5]

theorem empty_4418 : search 184 [2015584] 7 163730 4 8 5 9 [4] = [] := by
  rw [shape_4418]
  rw [leaf_4419, leaf_4420, empty_4421]
  rfl
