import Conway.Z11Kernel
import Conway.Z11Kernel.L6288
import Conway.Z11Kernel.L6289
import Conway.Z11Kernel.L6290
import Conway.Z11Kernel.E6291

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6287 : rowOpen [2015584] 8 579746 3 9 [3] = true := by
  decide +kernel

theorem step_6287_0 : step 0 [2015584] 8 579746 3 9 5 [3] = some (9, 579746, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6287_1 : step 1 [2015584] 8 579746 3 9 5 [3] = some (9, 2259362, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_6287_2 : step 2 [2015584] 8 579746 3 9 5 [3] = some (9, 3938978, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_6287_3 : step 3 [2015584] 8 579746 3 9 5 [3] = some (9, 5618594, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6287_4 : step 4 [2015584] 8 579746 3 9 5 [3] = none := by
  decide +kernel

theorem step_6287_5 : step 5 [2015584] 8 579746 3 9 5 [3] = none := by
  decide +kernel

theorem shape_6287 : search 183 [2015584] 8 579746 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 579746 3 9 5 9 [3] ++ search 182 [2015584] 9 2259362 2 8 5 9 [2]) ++ search 182 [2015584] 9 3938978 1 5 5 9 [1]) ++ search 182 [2015584] 9 5618594 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6287]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6287_0, step_6287_1, step_6287_2, step_6287_3, step_6287_4, step_6287_5]

theorem empty_6287 : search 183 [2015584] 8 579746 3 9 5 9 [3] = [] := by
  rw [shape_6287]
  rw [leaf_6288, leaf_6289, leaf_6290, empty_6291]
  rfl
