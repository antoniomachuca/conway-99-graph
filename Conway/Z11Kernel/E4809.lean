import Conway.Z11Kernel
import Conway.Z11Kernel.L4810
import Conway.Z11Kernel.L4811
import Conway.Z11Kernel.E4812
import Conway.Z11Kernel.L4832
import Conway.Z11Kernel.L4833

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4809 : rowOpen [2015584, 3843074] 5 4322 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4809_0 : step 0 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = some (6, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4809_1 : step 1 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = some (6, 12098, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_4809_2 : step 2 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = some (6, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4809_3 : step 3 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = some (6, 27650, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_4809_4 : step 4 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = some (6, 35426, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_4809_5 : step 5 [2015584, 3843074] 5 4322 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4809 : search 178 [2015584, 3843074] 5 4322 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 3843074] 6 4322 7 17 5 9 [7, 11] ++ search 177 [2015584, 3843074] 6 12098 6 16 5 9 [6, 9]) ++ search 177 [2015584, 3843074] 6 19874 5 13 5 9 [5, 7]) ++ search 177 [2015584, 3843074] 6 27650 4 8 5 9 [4, 5]) ++ search 177 [2015584, 3843074] 6 35426 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4809]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4809_0, step_4809_1, step_4809_2, step_4809_3, step_4809_4, step_4809_5]

theorem empty_4809 : search 178 [2015584, 3843074] 5 4322 7 17 5 9 [7, 11] = [] := by
  rw [shape_4809]
  rw [leaf_4810, leaf_4811, empty_4812, leaf_4832, leaf_4833]
  rfl
