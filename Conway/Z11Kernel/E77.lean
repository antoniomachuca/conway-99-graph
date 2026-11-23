import Conway.Z11Kernel
import Conway.Z11Kernel.L78
import Conway.Z11Kernel.E79

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_77 : rowOpen [112014] 7 197247 2 2 [0] = true := by
  decide +kernel

theorem step_77_0 : step 0 [112014] 7 197247 2 2 5 [0] = some (8, 197247, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_77_1 : step 1 [112014] 7 197247 2 2 5 [0] = some (8, 477183, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_77_2 : step 2 [112014] 7 197247 2 2 5 [0] = none := by
  decide +kernel

theorem step_77_3 : step 3 [112014] 7 197247 2 2 5 [0] = none := by
  decide +kernel

theorem step_77_4 : step 4 [112014] 7 197247 2 2 5 [0] = none := by
  decide +kernel

theorem step_77_5 : step 5 [112014] 7 197247 2 2 5 [0] = none := by
  decide +kernel

theorem shape_77 : search 184 [112014] 7 197247 2 2 5 9 [0] =
    (((((search 183 [112014] 8 197247 2 2 5 9 [0] ++ search 183 [112014] 8 477183 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_77]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_77_0, step_77_1, step_77_2, step_77_3, step_77_4, step_77_5]

theorem empty_77 : search 184 [112014] 7 197247 2 2 5 9 [0] = [] := by
  rw [shape_77]
  rw [leaf_78, empty_79]
  rfl
