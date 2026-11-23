import Conway.Z11Kernel
import Conway.Z11Kernel.L2453
import Conway.Z11Kernel.L2454
import Conway.Z11Kernel.E2455

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2452 : rowOpen [2015584] 8 997922 2 4 [2] = true := by
  decide +kernel

theorem step_2452_0 : step 0 [2015584] 8 997922 2 4 5 [2] = some (9, 997922, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2452_1 : step 1 [2015584] 8 997922 2 4 5 [2] = some (9, 2677538, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_2452_2 : step 2 [2015584] 8 997922 2 4 5 [2] = some (9, 4357154, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2452_3 : step 3 [2015584] 8 997922 2 4 5 [2] = none := by
  decide +kernel

theorem step_2452_4 : step 4 [2015584] 8 997922 2 4 5 [2] = none := by
  decide +kernel

theorem step_2452_5 : step 5 [2015584] 8 997922 2 4 5 [2] = none := by
  decide +kernel

theorem shape_2452 : search 183 [2015584] 8 997922 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 997922 2 4 5 9 [2] ++ search 182 [2015584] 9 2677538 1 3 5 9 [1]) ++ search 182 [2015584] 9 4357154 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2452]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2452_0, step_2452_1, step_2452_2, step_2452_3, step_2452_4, step_2452_5]

theorem empty_2452 : search 183 [2015584] 8 997922 2 4 5 9 [2] = [] := by
  rw [shape_2452]
  rw [leaf_2453, leaf_2454, empty_2455]
  rfl
