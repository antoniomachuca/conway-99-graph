import Conway.Z11Kernel
import Conway.Z11Kernel.L5480
import Conway.Z11Kernel.E5481

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5479 : rowOpen [2015584, 5897234] 7 205202 2 2 [2, 6] = true := by
  decide +kernel

theorem step_5479_0 : step 0 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = some (8, 205202, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_5479_1 : step 1 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = some (8, 485138, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5479_2 : step 2 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_5479_3 : step 3 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_5479_4 : step 4 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_5479_5 : step 5 [2015584, 5897234] 7 205202 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_5479 : search 176 [2015584, 5897234] 7 205202 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 5897234] 8 205202 2 2 5 9 [2, 6] ++ search 175 [2015584, 5897234] 8 485138 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5479]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5479_0, step_5479_1, step_5479_2, step_5479_3, step_5479_4, step_5479_5]

theorem empty_5479 : search 176 [2015584, 5897234] 7 205202 2 2 5 9 [2, 6] = [] := by
  rw [shape_5479]
  rw [leaf_5480, empty_5481]
  rfl
