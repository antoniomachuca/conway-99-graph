import Conway.Z11Kernel
import Conway.Z11Kernel.L3390
import Conway.Z11Kernel.L3391
import Conway.Z11Kernel.E3392

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3389 : rowOpen [2015584] 8 484922 2 4 [2] = true := by
  decide +kernel

theorem step_3389_0 : step 0 [2015584] 8 484922 2 4 5 [2] = some (9, 484922, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3389_1 : step 1 [2015584] 8 484922 2 4 5 [2] = some (9, 2164538, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_3389_2 : step 2 [2015584] 8 484922 2 4 5 [2] = some (9, 3844154, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3389_3 : step 3 [2015584] 8 484922 2 4 5 [2] = none := by
  decide +kernel

theorem step_3389_4 : step 4 [2015584] 8 484922 2 4 5 [2] = none := by
  decide +kernel

theorem step_3389_5 : step 5 [2015584] 8 484922 2 4 5 [2] = none := by
  decide +kernel

theorem shape_3389 : search 183 [2015584] 8 484922 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 484922 2 4 5 9 [2] ++ search 182 [2015584] 9 2164538 1 3 5 9 [1]) ++ search 182 [2015584] 9 3844154 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3389]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3389_0, step_3389_1, step_3389_2, step_3389_3, step_3389_4, step_3389_5]

theorem empty_3389 : search 183 [2015584] 8 484922 2 4 5 9 [2] = [] := by
  rw [shape_3389]
  rw [leaf_3390, leaf_3391, empty_3392]
  rfl
