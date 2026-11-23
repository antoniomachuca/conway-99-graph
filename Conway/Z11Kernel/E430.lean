import Conway.Z11Kernel
import Conway.Z11Kernel.E431

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_430 : rowOpen [112014] 8 948939 0 0 [0] = true := by
  decide +kernel

theorem step_430_0 : step 0 [112014] 8 948939 0 0 5 [0] = some (9, 948939, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_430_1 : step 1 [112014] 8 948939 0 0 5 [0] = none := by
  decide +kernel

theorem step_430_2 : step 2 [112014] 8 948939 0 0 5 [0] = none := by
  decide +kernel

theorem step_430_3 : step 3 [112014] 8 948939 0 0 5 [0] = none := by
  decide +kernel

theorem step_430_4 : step 4 [112014] 8 948939 0 0 5 [0] = none := by
  decide +kernel

theorem step_430_5 : step 5 [112014] 8 948939 0 0 5 [0] = none := by
  decide +kernel

theorem shape_430 : search 183 [112014] 8 948939 0 0 5 9 [0] =
    (((((search 182 [112014] 9 948939 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_430]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_430_0, step_430_1, step_430_2, step_430_3, step_430_4, step_430_5]

theorem empty_430 : search 183 [112014] 8 948939 0 0 5 9 [0] = [] := by
  rw [shape_430]
  rw [empty_431]
  rfl
