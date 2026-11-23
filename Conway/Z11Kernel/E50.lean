import Conway.Z11Kernel
import Conway.Z11Kernel.L51
import Conway.Z11Kernel.E52

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_50 : rowOpen [112014] 8 483663 1 1 [0] = true := by
  decide +kernel

theorem step_50_0 : step 0 [112014] 8 483663 1 1 5 [0] = some (9, 483663, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_50_1 : step 1 [112014] 8 483663 1 1 5 [0] = some (9, 2163279, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_50_2 : step 2 [112014] 8 483663 1 1 5 [0] = none := by
  decide +kernel

theorem step_50_3 : step 3 [112014] 8 483663 1 1 5 [0] = none := by
  decide +kernel

theorem step_50_4 : step 4 [112014] 8 483663 1 1 5 [0] = none := by
  decide +kernel

theorem step_50_5 : step 5 [112014] 8 483663 1 1 5 [0] = none := by
  decide +kernel

theorem shape_50 : search 183 [112014] 8 483663 1 1 5 9 [0] =
    (((((search 182 [112014] 9 483663 1 1 5 9 [0] ++ search 182 [112014] 9 2163279 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_50]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_50_0, step_50_1, step_50_2, step_50_3, step_50_4, step_50_5]

theorem empty_50 : search 183 [112014] 8 483663 1 1 5 9 [0] = [] := by
  rw [shape_50]
  rw [leaf_51, empty_52]
  rfl
