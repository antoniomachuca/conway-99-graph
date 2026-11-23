import Conway.Z11Kernel
import Conway.Z11Kernel.L49
import Conway.Z11Kernel.E50

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_48 : rowOpen [112014] 7 203727 2 2 [0] = true := by
  decide +kernel

theorem step_48_0 : step 0 [112014] 7 203727 2 2 5 [0] = some (8, 203727, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_48_1 : step 1 [112014] 7 203727 2 2 5 [0] = some (8, 483663, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_48_2 : step 2 [112014] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_48_3 : step 3 [112014] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_48_4 : step 4 [112014] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem step_48_5 : step 5 [112014] 7 203727 2 2 5 [0] = none := by
  decide +kernel

theorem shape_48 : search 184 [112014] 7 203727 2 2 5 9 [0] =
    (((((search 183 [112014] 8 203727 2 2 5 9 [0] ++ search 183 [112014] 8 483663 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_48]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_48_0, step_48_1, step_48_2, step_48_3, step_48_4, step_48_5]

theorem empty_48 : search 184 [112014] 7 203727 2 2 5 9 [0] = [] := by
  rw [shape_48]
  rw [leaf_49, empty_50]
  rfl
