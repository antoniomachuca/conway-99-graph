import Conway.Z11Kernel
import Conway.Z11Kernel.L4322
import Conway.Z11Kernel.L4323
import Conway.Z11Kernel.E4324
import Conway.Z11Kernel.E4418
import Conway.Z11Kernel.L4469

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4321 : rowOpen [2015584] 6 23762 7 17 [7] = true := by
  decide +kernel

theorem step_4321_0 : step 0 [2015584] 6 23762 7 17 5 [7] = some (7, 23762, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_4321_1 : step 1 [2015584] 6 23762 7 17 5 [7] = some (7, 70418, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_4321_2 : step 2 [2015584] 6 23762 7 17 5 [7] = some (7, 117074, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_4321_3 : step 3 [2015584] 6 23762 7 17 5 [7] = some (7, 163730, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4321_4 : step 4 [2015584] 6 23762 7 17 5 [7] = some (7, 210386, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_4321_5 : step 5 [2015584] 6 23762 7 17 5 [7] = none := by
  decide +kernel

theorem shape_4321 : search 185 [2015584] 6 23762 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 23762 7 17 5 9 [7] ++ search 184 [2015584] 7 70418 6 16 5 9 [6]) ++ search 184 [2015584] 7 117074 5 13 5 9 [5]) ++ search 184 [2015584] 7 163730 4 8 5 9 [4]) ++ search 184 [2015584] 7 210386 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4321]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4321_0, step_4321_1, step_4321_2, step_4321_3, step_4321_4, step_4321_5]

theorem empty_4321 : search 185 [2015584] 6 23762 7 17 5 9 [7] = [] := by
  rw [shape_4321]
  rw [leaf_4322, leaf_4323, empty_4324, empty_4418, leaf_4469]
  rfl
