import Conway.Z11Kernel
import Conway.Z11Kernel.E3497
import Conway.Z11Kernel.L3518
import Conway.Z11Kernel.L3519

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3496 : rowOpen [2015584, 3999674] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3496_0 : step 0 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3496_1 : step 1 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 7]) := by
  decide +kernel

theorem step_3496_2 : step 2 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 3]) := by
  decide +kernel

theorem step_3496_3 : step 3 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_3496_4 : step 4 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_3496_5 : step 5 [2015584, 3999674] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3496 : search 178 [2015584, 3999674] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 3999674] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 3999674] 6 11018 6 16 5 9 [6, 7]) ++ search 177 [2015584, 3999674] 6 18794 5 13 5 9 [5, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3496]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3496_0, step_3496_1, step_3496_2, step_3496_3, step_3496_4, step_3496_5]

theorem empty_3496 : search 178 [2015584, 3999674] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3496]
  rw [empty_3497, leaf_3518, leaf_3519]
  rfl
