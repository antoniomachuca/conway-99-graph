import Conway.Z11Kernel
import Conway.Z11Kernel.L6197
import Conway.Z11Kernel.E6198
import Conway.Z11Kernel.L6212

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6196 : rowOpen [2015584, 4296674] 7 126146 3 5 [3, 7] = true := by
  decide +kernel

theorem step_6196_0 : step 0 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = some (8, 126146, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6196_1 : step 1 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = some (8, 406082, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6196_2 : step 2 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = some (8, 686018, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_6196_3 : step 3 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_6196_4 : step 4 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_6196_5 : step 5 [2015584, 4296674] 7 126146 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_6196 : search 176 [2015584, 4296674] 7 126146 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4296674] 8 126146 3 5 5 9 [3, 7] ++ search 175 [2015584, 4296674] 8 406082 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4296674] 8 686018 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6196]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6196_0, step_6196_1, step_6196_2, step_6196_3, step_6196_4, step_6196_5]

theorem empty_6196 : search 176 [2015584, 4296674] 7 126146 3 5 5 9 [3, 7] = [] := by
  rw [shape_6196]
  rw [leaf_6197, empty_6198, leaf_6212]
  rfl
