import Conway.Z11Kernel
import Conway.Z11Kernel.L4672
import Conway.Z11Kernel.L4673
import Conway.Z11Kernel.E4674
import Conway.Z11Kernel.L4694
import Conway.Z11Kernel.L4695

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4671 : rowOpen [2015584, 4542914] 5 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4671_0 : step 0 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = some (6, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4671_1 : step 1 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = some (6, 12098, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_4671_2 : step 2 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = some (6, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4671_3 : step 3 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = some (6, 27650, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_4671_4 : step 4 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = some (6, 35426, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_4671_5 : step 5 [2015584, 4542914] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4671 : search 178 [2015584, 4542914] 5 4322 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 4542914] 6 4322 7 17 5 9 [7, 11] ++ search 177 [2015584, 4542914] 6 12098 6 16 5 9 [6, 9]) ++ search 177 [2015584, 4542914] 6 19874 5 13 5 9 [5, 7]) ++ search 177 [2015584, 4542914] 6 27650 4 8 5 9 [4, 5]) ++ search 177 [2015584, 4542914] 6 35426 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4671]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4671_0, step_4671_1, step_4671_2, step_4671_3, step_4671_4, step_4671_5]

theorem empty_4671 : search 178 [2015584, 4542914] 5 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4671]
  rw [leaf_4672, leaf_4673, empty_4674, leaf_4694, leaf_4695]
  rfl
