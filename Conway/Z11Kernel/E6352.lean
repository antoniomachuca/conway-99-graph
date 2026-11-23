import Conway.Z11Kernel
import Conway.Z11Kernel.L6353
import Conway.Z11Kernel.L6354
import Conway.Z11Kernel.E6355

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6352 : rowOpen [2015584, 4218914] 8 483842 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6352_0 : step 0 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = some (9, 483842, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6352_1 : step 1 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = some (9, 2163458, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6352_2 : step 2 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = some (9, 3843074, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6352_3 : step 3 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6352_4 : step 4 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6352_5 : step 5 [2015584, 4218914] 8 483842 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6352 : search 175 [2015584, 4218914] 8 483842 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4218914] 9 483842 2 4 5 9 [2, 4] ++ search 174 [2015584, 4218914] 9 2163458 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4218914] 9 3843074 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6352]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6352_0, step_6352_1, step_6352_2, step_6352_3, step_6352_4, step_6352_5]

theorem empty_6352 : search 175 [2015584, 4218914] 8 483842 2 4 5 9 [2, 4] = [] := by
  rw [shape_6352]
  rw [leaf_6353, leaf_6354, empty_6355]
  rfl
