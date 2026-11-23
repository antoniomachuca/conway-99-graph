import Conway.Z11Kernel
import Conway.Z11Kernel.L117
import Conway.Z11Kernel.E118

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_116 : rowOpen [112014] 7 106527 2 2 [0] = true := by
  decide +kernel

theorem step_116_0 : step 0 [112014] 7 106527 2 2 5 [0] = some (8, 106527, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_116_1 : step 1 [112014] 7 106527 2 2 5 [0] = some (8, 386463, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_116_2 : step 2 [112014] 7 106527 2 2 5 [0] = none := by
  decide +kernel

theorem step_116_3 : step 3 [112014] 7 106527 2 2 5 [0] = none := by
  decide +kernel

theorem step_116_4 : step 4 [112014] 7 106527 2 2 5 [0] = none := by
  decide +kernel

theorem step_116_5 : step 5 [112014] 7 106527 2 2 5 [0] = none := by
  decide +kernel

theorem shape_116 : search 184 [112014] 7 106527 2 2 5 9 [0] =
    (((((search 183 [112014] 8 106527 2 2 5 9 [0] ++ search 183 [112014] 8 386463 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_116]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_116_0, step_116_1, step_116_2, step_116_3, step_116_4, step_116_5]

theorem empty_116 : search 184 [112014] 7 106527 2 2 5 9 [0] = [] := by
  rw [shape_116]
  rw [leaf_117, empty_118]
  rfl
