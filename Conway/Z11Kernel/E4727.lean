import Conway.Z11Kernel
import Conway.Z11Kernel.L4728
import Conway.Z11Kernel.L4729
import Conway.Z11Kernel.E4730
import Conway.Z11Kernel.L4740

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4727 : rowOpen [2015584, 7108994] 6 19874 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4727_0 : step 0 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = some (7, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4727_1 : step 1 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = some (7, 66530, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_4727_2 : step 2 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = some (7, 113186, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4727_3 : step 3 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = some (7, 159842, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_4727_4 : step 4 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4727_5 : step 5 [2015584, 7108994] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4727 : search 177 [2015584, 7108994] 6 19874 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 7108994] 7 19874 5 13 5 9 [5, 7] ++ search 176 [2015584, 7108994] 7 66530 4 12 5 9 [4, 5]) ++ search 176 [2015584, 7108994] 7 113186 3 9 5 9 [3, 3]) ++ search 176 [2015584, 7108994] 7 159842 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4727]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4727_0, step_4727_1, step_4727_2, step_4727_3, step_4727_4, step_4727_5]

theorem empty_4727 : search 177 [2015584, 7108994] 6 19874 5 13 5 9 [5, 7] = [] := by
  rw [shape_4727]
  rw [leaf_4728, leaf_4729, empty_4730, leaf_4740]
  rfl
