import Conway.Z11Kernel
import Conway.Z11Kernel.L7128
import Conway.Z11Kernel.L7129
import Conway.Z11Kernel.E7130
import Conway.Z11Kernel.L7181

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7127 : rowOpen [2015584] 6 23978 6 12 [6] = true := by
  decide +kernel

theorem step_7127_0 : step 0 [2015584] 6 23978 6 12 5 [6] = some (7, 23978, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_7127_1 : step 1 [2015584] 6 23978 6 12 5 [6] = some (7, 70634, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_7127_2 : step 2 [2015584] 6 23978 6 12 5 [6] = some (7, 117290, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7127_3 : step 3 [2015584] 6 23978 6 12 5 [6] = some (7, 163946, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_7127_4 : step 4 [2015584] 6 23978 6 12 5 [6] = none := by
  decide +kernel

theorem step_7127_5 : step 5 [2015584] 6 23978 6 12 5 [6] = none := by
  decide +kernel

theorem shape_7127 : search 185 [2015584] 6 23978 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 23978 6 12 5 9 [6] ++ search 184 [2015584] 7 70634 5 11 5 9 [5]) ++ search 184 [2015584] 7 117290 4 8 5 9 [4]) ++ search 184 [2015584] 7 163946 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7127]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7127_0, step_7127_1, step_7127_2, step_7127_3, step_7127_4, step_7127_5]

theorem empty_7127 : search 185 [2015584] 6 23978 6 12 5 9 [6] = [] := by
  rw [shape_7127]
  rw [leaf_7128, leaf_7129, empty_7130, leaf_7181]
  rfl
