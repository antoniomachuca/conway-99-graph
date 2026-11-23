import Conway.Z11Kernel
import Conway.Z11Kernel.L194
import Conway.Z11Kernel.E195
import Conway.Z11Kernel.L203
import Conway.Z11Kernel.L204

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_193 : rowOpen [112014] 5 1983 6 14 [8] = true := by
  decide +kernel

theorem step_193_0 : step 0 [112014] 5 1983 6 14 5 [8] = some (6, 1983, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_193_1 : step 1 [112014] 5 1983 6 14 5 [8] = some (6, 9759, 5, 13, 5, [6]) := by
  decide +kernel

theorem step_193_2 : step 2 [112014] 5 1983 6 14 5 [8] = some (6, 17535, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_193_3 : step 3 [112014] 5 1983 6 14 5 [8] = some (6, 25311, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_193_4 : step 4 [112014] 5 1983 6 14 5 [8] = none := by
  decide +kernel

theorem step_193_5 : step 5 [112014] 5 1983 6 14 5 [8] = none := by
  decide +kernel

theorem shape_193 : search 186 [112014] 5 1983 6 14 5 9 [8] =
    (((((search 185 [112014] 6 1983 6 14 5 9 [8] ++ search 185 [112014] 6 9759 5 13 5 9 [6]) ++ search 185 [112014] 6 17535 4 10 5 9 [4]) ++ search 185 [112014] 6 25311 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_193]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_193_0, step_193_1, step_193_2, step_193_3, step_193_4, step_193_5]

theorem empty_193 : search 186 [112014] 5 1983 6 14 5 9 [8] = [] := by
  rw [shape_193]
  rw [leaf_194, empty_195, leaf_203, leaf_204]
  rfl
