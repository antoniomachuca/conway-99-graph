import Conway.Z11Kernel
import Conway.Z11Kernel.L219
import Conway.Z11Kernel.L220
import Conway.Z11Kernel.E221

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_218 : rowOpen [112014] 6 9975 4 6 [4] = true := by
  decide +kernel

theorem step_218_0 : step 0 [112014] 6 9975 4 6 5 [4] = some (7, 9975, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_218_1 : step 1 [112014] 6 9975 4 6 5 [4] = some (7, 56631, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_218_2 : step 2 [112014] 6 9975 4 6 5 [4] = some (7, 103287, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_218_3 : step 3 [112014] 6 9975 4 6 5 [4] = none := by
  decide +kernel

theorem step_218_4 : step 4 [112014] 6 9975 4 6 5 [4] = none := by
  decide +kernel

theorem step_218_5 : step 5 [112014] 6 9975 4 6 5 [4] = none := by
  decide +kernel

theorem shape_218 : search 185 [112014] 6 9975 4 6 5 9 [4] =
    (((((search 184 [112014] 7 9975 4 6 5 9 [4] ++ search 184 [112014] 7 56631 3 5 5 9 [2]) ++ search 184 [112014] 7 103287 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_218]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_218_0, step_218_1, step_218_2, step_218_3, step_218_4, step_218_5]

theorem empty_218 : search 185 [112014] 6 9975 4 6 5 9 [4] = [] := by
  rw [shape_218]
  rw [leaf_219, leaf_220, empty_221]
  rfl
