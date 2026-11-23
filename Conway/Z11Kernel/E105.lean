import Conway.Z11Kernel
import Conway.Z11Kernel.L106
import Conway.Z11Kernel.L107
import Conway.Z11Kernel.L108

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_105 : rowOpen [112014] 7 151887 2 4 [0] = true := by
  decide +kernel

theorem step_105_0 : step 0 [112014] 7 151887 2 4 5 [0] = some (8, 151887, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_105_1 : step 1 [112014] 7 151887 2 4 5 [0] = some (8, 431823, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_105_2 : step 2 [112014] 7 151887 2 4 5 [0] = some (8, 711759, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_105_3 : step 3 [112014] 7 151887 2 4 5 [0] = none := by
  decide +kernel

theorem step_105_4 : step 4 [112014] 7 151887 2 4 5 [0] = none := by
  decide +kernel

theorem step_105_5 : step 5 [112014] 7 151887 2 4 5 [0] = none := by
  decide +kernel

theorem shape_105 : search 184 [112014] 7 151887 2 4 5 9 [0] =
    (((((search 183 [112014] 8 151887 2 4 5 9 [0] ++ search 183 [112014] 8 431823 1 3 5 9 [0]) ++ search 183 [112014] 8 711759 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_105]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_105_0, step_105_1, step_105_2, step_105_3, step_105_4, step_105_5]

theorem empty_105 : search 184 [112014] 7 151887 2 4 5 9 [0] = [] := by
  rw [shape_105]
  rw [leaf_106, leaf_107, leaf_108]
  rfl
