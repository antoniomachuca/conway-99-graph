import Conway.Z11Kernel
import Conway.Z11Kernel.E6525

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6524 : rowOpen [2015584] 8 719714 0 0 [0] = true := by
  decide +kernel

theorem step_6524_0 : step 0 [2015584] 8 719714 0 0 5 [0] = some (9, 719714, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6524_1 : step 1 [2015584] 8 719714 0 0 5 [0] = none := by
  decide +kernel

theorem step_6524_2 : step 2 [2015584] 8 719714 0 0 5 [0] = none := by
  decide +kernel

theorem step_6524_3 : step 3 [2015584] 8 719714 0 0 5 [0] = none := by
  decide +kernel

theorem step_6524_4 : step 4 [2015584] 8 719714 0 0 5 [0] = none := by
  decide +kernel

theorem step_6524_5 : step 5 [2015584] 8 719714 0 0 5 [0] = none := by
  decide +kernel

theorem shape_6524 : search 183 [2015584] 8 719714 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 719714 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6524]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6524_0, step_6524_1, step_6524_2, step_6524_3, step_6524_4, step_6524_5]

theorem empty_6524 : search 183 [2015584] 8 719714 0 0 5 9 [0] = [] := by
  rw [shape_6524]
  rw [empty_6525]
  rfl
