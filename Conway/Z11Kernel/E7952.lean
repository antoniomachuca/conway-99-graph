import Conway.Z11Kernel
import Conway.Z11Kernel.E7953

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7952 : rowOpen [2015584] 8 718634 0 0 [0] = true := by
  decide +kernel

theorem step_7952_0 : step 0 [2015584] 8 718634 0 0 5 [0] = some (9, 718634, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7952_1 : step 1 [2015584] 8 718634 0 0 5 [0] = none := by
  decide +kernel

theorem step_7952_2 : step 2 [2015584] 8 718634 0 0 5 [0] = none := by
  decide +kernel

theorem step_7952_3 : step 3 [2015584] 8 718634 0 0 5 [0] = none := by
  decide +kernel

theorem step_7952_4 : step 4 [2015584] 8 718634 0 0 5 [0] = none := by
  decide +kernel

theorem step_7952_5 : step 5 [2015584] 8 718634 0 0 5 [0] = none := by
  decide +kernel

theorem shape_7952 : search 183 [2015584] 8 718634 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 718634 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7952]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7952_0, step_7952_1, step_7952_2, step_7952_3, step_7952_4, step_7952_5]

theorem empty_7952 : search 183 [2015584] 8 718634 0 0 5 9 [0] = [] := by
  rw [shape_7952]
  rw [empty_7953]
  rfl
