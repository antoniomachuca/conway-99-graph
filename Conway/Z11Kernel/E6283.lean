import Conway.Z11Kernel
import Conway.Z11Kernel.E6284
import Conway.Z11Kernel.L6383
import Conway.Z11Kernel.E6384
import Conway.Z11Kernel.E6471

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6283 : rowOpen [2015584] 6 19874 5 13 [5] = true := by
  decide +kernel

theorem step_6283_0 : step 0 [2015584] 6 19874 5 13 5 [5] = some (7, 19874, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6283_1 : step 1 [2015584] 6 19874 5 13 5 [5] = some (7, 66530, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_6283_2 : step 2 [2015584] 6 19874 5 13 5 [5] = some (7, 113186, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6283_3 : step 3 [2015584] 6 19874 5 13 5 [5] = some (7, 159842, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6283_4 : step 4 [2015584] 6 19874 5 13 5 [5] = none := by
  decide +kernel

theorem step_6283_5 : step 5 [2015584] 6 19874 5 13 5 [5] = none := by
  decide +kernel

theorem shape_6283 : search 185 [2015584] 6 19874 5 13 5 9 [5] =
    (((((search 184 [2015584] 7 19874 5 13 5 9 [5] ++ search 184 [2015584] 7 66530 4 12 5 9 [4]) ++ search 184 [2015584] 7 113186 3 9 5 9 [3]) ++ search 184 [2015584] 7 159842 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6283]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6283_0, step_6283_1, step_6283_2, step_6283_3, step_6283_4, step_6283_5]

theorem empty_6283 : search 185 [2015584] 6 19874 5 13 5 9 [5] = [] := by
  rw [shape_6283]
  rw [empty_6284, leaf_6383, empty_6384, empty_6471]
  rfl
