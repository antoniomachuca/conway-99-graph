import Conway.Z11Kernel
import Conway.Z11Kernel.L4328
import Conway.Z11Kernel.L4329
import Conway.Z11Kernel.L4330
import Conway.Z11Kernel.E4331

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4327 : rowOpen [2015584] 8 676946 3 9 [3] = true := by
  decide +kernel

theorem step_4327_0 : step 0 [2015584] 8 676946 3 9 5 [3] = some (9, 676946, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4327_1 : step 1 [2015584] 8 676946 3 9 5 [3] = some (9, 2356562, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_4327_2 : step 2 [2015584] 8 676946 3 9 5 [3] = some (9, 4036178, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_4327_3 : step 3 [2015584] 8 676946 3 9 5 [3] = some (9, 5715794, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4327_4 : step 4 [2015584] 8 676946 3 9 5 [3] = none := by
  decide +kernel

theorem step_4327_5 : step 5 [2015584] 8 676946 3 9 5 [3] = none := by
  decide +kernel

theorem shape_4327 : search 183 [2015584] 8 676946 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 676946 3 9 5 9 [3] ++ search 182 [2015584] 9 2356562 2 8 5 9 [2]) ++ search 182 [2015584] 9 4036178 1 5 5 9 [1]) ++ search 182 [2015584] 9 5715794 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4327]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4327_0, step_4327_1, step_4327_2, step_4327_3, step_4327_4, step_4327_5]

theorem empty_4327 : search 183 [2015584] 8 676946 3 9 5 9 [3] = [] := by
  rw [shape_4327]
  rw [leaf_4328, leaf_4329, leaf_4330, empty_4331]
  rfl
