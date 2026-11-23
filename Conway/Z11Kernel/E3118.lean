import Conway.Z11Kernel
import Conway.Z11Kernel.E3119
import Conway.Z11Kernel.L3132

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3118 : rowOpen [2015584, 4582874] 7 119882 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3118_0 : step 0 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = some (8, 119882, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3118_1 : step 1 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = some (8, 399818, 1, 3, 5, [1, 0]) := by
  decide +kernel

theorem step_3118_2 : step 2 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3118_3 : step 3 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3118_4 : step 4 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3118_5 : step 5 [2015584, 4582874] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3118 : search 176 [2015584, 4582874] 7 119882 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 4582874] 8 119882 2 4 5 9 [2, 4] ++ search 175 [2015584, 4582874] 8 399818 1 3 5 9 [1, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3118]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3118_0, step_3118_1, step_3118_2, step_3118_3, step_3118_4, step_3118_5]

theorem empty_3118 : search 176 [2015584, 4582874] 7 119882 2 4 5 9 [2, 4] = [] := by
  rw [shape_3118]
  rw [empty_3119, leaf_3132]
  rfl
