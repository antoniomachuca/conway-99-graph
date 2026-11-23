import Conway.Z11Kernel
import Conway.Z11Kernel.L5679
import Conway.Z11Kernel.E5680

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5678 : rowOpen [2015584] 7 205202 2 2 [2] = true := by
  decide +kernel

theorem step_5678_0 : step 0 [2015584] 7 205202 2 2 5 [2] = some (8, 205202, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_5678_1 : step 1 [2015584] 7 205202 2 2 5 [2] = some (8, 485138, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_5678_2 : step 2 [2015584] 7 205202 2 2 5 [2] = none := by
  decide +kernel

theorem step_5678_3 : step 3 [2015584] 7 205202 2 2 5 [2] = none := by
  decide +kernel

theorem step_5678_4 : step 4 [2015584] 7 205202 2 2 5 [2] = none := by
  decide +kernel

theorem step_5678_5 : step 5 [2015584] 7 205202 2 2 5 [2] = none := by
  decide +kernel

theorem shape_5678 : search 184 [2015584] 7 205202 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 205202 2 2 5 9 [2] ++ search 183 [2015584] 8 485138 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5678]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5678_0, step_5678_1, step_5678_2, step_5678_3, step_5678_4, step_5678_5]

theorem empty_5678 : search 184 [2015584] 7 205202 2 2 5 9 [2] = [] := by
  rw [shape_5678]
  rw [leaf_5679, empty_5680]
  rfl
