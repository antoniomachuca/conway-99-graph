import Conway.Z11Kernel
import Conway.Z11Kernel.L4940
import Conway.Z11Kernel.E4941
import Conway.Z11Kernel.E4991

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4939 : rowOpen [2015584] 7 126146 3 5 [3] = true := by
  decide +kernel

theorem step_4939_0 : step 0 [2015584] 7 126146 3 5 5 [3] = some (8, 126146, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_4939_1 : step 1 [2015584] 7 126146 3 5 5 [3] = some (8, 406082, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4939_2 : step 2 [2015584] 7 126146 3 5 5 [3] = some (8, 686018, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_4939_3 : step 3 [2015584] 7 126146 3 5 5 [3] = none := by
  decide +kernel

theorem step_4939_4 : step 4 [2015584] 7 126146 3 5 5 [3] = none := by
  decide +kernel

theorem step_4939_5 : step 5 [2015584] 7 126146 3 5 5 [3] = none := by
  decide +kernel

theorem shape_4939 : search 184 [2015584] 7 126146 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 126146 3 5 5 9 [3] ++ search 183 [2015584] 8 406082 2 4 5 9 [2]) ++ search 183 [2015584] 8 686018 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4939]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4939_0, step_4939_1, step_4939_2, step_4939_3, step_4939_4, step_4939_5]

theorem empty_4939 : search 184 [2015584] 7 126146 3 5 5 9 [3] = [] := by
  rw [shape_4939]
  rw [leaf_4940, empty_4941, empty_4991]
  rfl
