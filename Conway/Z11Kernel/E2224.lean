import Conway.Z11Kernel
import Conway.Z11Kernel.L2225
import Conway.Z11Kernel.L2226
import Conway.Z11Kernel.E2227

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2224 : rowOpen [336194] 8 578272 2 4 [0] = true := by
  decide +kernel

theorem step_2224_0 : step 0 [336194] 8 578272 2 4 5 [0] = some (9, 578272, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2224_1 : step 1 [336194] 8 578272 2 4 5 [0] = some (9, 2257888, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2224_2 : step 2 [336194] 8 578272 2 4 5 [0] = some (9, 3937504, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2224_3 : step 3 [336194] 8 578272 2 4 5 [0] = none := by
  decide +kernel

theorem step_2224_4 : step 4 [336194] 8 578272 2 4 5 [0] = none := by
  decide +kernel

theorem step_2224_5 : step 5 [336194] 8 578272 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2224 : search 183 [336194] 8 578272 2 4 5 9 [0] =
    (((((search 182 [336194] 9 578272 2 4 5 9 [0] ++ search 182 [336194] 9 2257888 1 3 5 9 [0]) ++ search 182 [336194] 9 3937504 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2224]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2224_0, step_2224_1, step_2224_2, step_2224_3, step_2224_4, step_2224_5]

theorem empty_2224 : search 183 [336194] 8 578272 2 4 5 9 [0] = [] := by
  rw [shape_2224]
  rw [leaf_2225, leaf_2226, empty_2227]
  rfl
