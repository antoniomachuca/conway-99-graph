import Conway.Z11Kernel
import Conway.Z11Kernel.E7856

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7855 : rowOpen [2015584] 8 951914 0 0 [0] = true := by
  decide +kernel

theorem step_7855_0 : step 0 [2015584] 8 951914 0 0 5 [0] = some (9, 951914, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7855_1 : step 1 [2015584] 8 951914 0 0 5 [0] = none := by
  decide +kernel

theorem step_7855_2 : step 2 [2015584] 8 951914 0 0 5 [0] = none := by
  decide +kernel

theorem step_7855_3 : step 3 [2015584] 8 951914 0 0 5 [0] = none := by
  decide +kernel

theorem step_7855_4 : step 4 [2015584] 8 951914 0 0 5 [0] = none := by
  decide +kernel

theorem step_7855_5 : step 5 [2015584] 8 951914 0 0 5 [0] = none := by
  decide +kernel

theorem shape_7855 : search 183 [2015584] 8 951914 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 951914 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7855]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7855_0, step_7855_1, step_7855_2, step_7855_3, step_7855_4, step_7855_5]

theorem empty_7855 : search 183 [2015584] 8 951914 0 0 5 9 [0] = [] := by
  rw [shape_7855]
  rw [empty_7856]
  rfl
