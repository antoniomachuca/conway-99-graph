import Conway.Z11Kernel
import Conway.Z11Kernel.L200
import Conway.Z11Kernel.L201
import Conway.Z11Kernel.L202

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_199 : rowOpen [112014] 7 149727 2 4 [0] = true := by
  decide +kernel

theorem step_199_0 : step 0 [112014] 7 149727 2 4 5 [0] = some (8, 149727, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_199_1 : step 1 [112014] 7 149727 2 4 5 [0] = some (8, 429663, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_199_2 : step 2 [112014] 7 149727 2 4 5 [0] = some (8, 709599, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_199_3 : step 3 [112014] 7 149727 2 4 5 [0] = none := by
  decide +kernel

theorem step_199_4 : step 4 [112014] 7 149727 2 4 5 [0] = none := by
  decide +kernel

theorem step_199_5 : step 5 [112014] 7 149727 2 4 5 [0] = none := by
  decide +kernel

theorem shape_199 : search 184 [112014] 7 149727 2 4 5 9 [0] =
    (((((search 183 [112014] 8 149727 2 4 5 9 [0] ++ search 183 [112014] 8 429663 1 3 5 9 [0]) ++ search 183 [112014] 8 709599 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_199]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_199_0, step_199_1, step_199_2, step_199_3, step_199_4, step_199_5]

theorem empty_199 : search 184 [112014] 7 149727 2 4 5 9 [0] = [] := by
  rw [shape_199]
  rw [leaf_200, leaf_201, leaf_202]
  rfl
