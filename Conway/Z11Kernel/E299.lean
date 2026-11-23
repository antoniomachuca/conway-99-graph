import Conway.Z11Kernel
import Conway.Z11Kernel.L300
import Conway.Z11Kernel.L301
import Conway.Z11Kernel.L302
import Conway.Z11Kernel.E303

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_299 : rowOpen [112014] 6 15603 6 14 [6] = true := by
  decide +kernel

theorem step_299_0 : step 0 [112014] 6 15603 6 14 5 [6] = some (7, 15603, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_299_1 : step 1 [112014] 6 15603 6 14 5 [6] = some (7, 62259, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_299_2 : step 2 [112014] 6 15603 6 14 5 [6] = some (7, 108915, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_299_3 : step 3 [112014] 6 15603 6 14 5 [6] = some (7, 155571, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_299_4 : step 4 [112014] 6 15603 6 14 5 [6] = none := by
  decide +kernel

theorem step_299_5 : step 5 [112014] 6 15603 6 14 5 [6] = none := by
  decide +kernel

theorem shape_299 : search 185 [112014] 6 15603 6 14 5 9 [6] =
    (((((search 184 [112014] 7 15603 6 14 5 9 [6] ++ search 184 [112014] 7 62259 5 13 5 9 [4]) ++ search 184 [112014] 7 108915 4 10 5 9 [2]) ++ search 184 [112014] 7 155571 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_299]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_299_0, step_299_1, step_299_2, step_299_3, step_299_4, step_299_5]

theorem empty_299 : search 185 [112014] 6 15603 6 14 5 9 [6] = [] := by
  rw [shape_299]
  rw [leaf_300, leaf_301, leaf_302, empty_303]
  rfl
