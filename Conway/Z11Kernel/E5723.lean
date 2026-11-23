import Conway.Z11Kernel
import Conway.Z11Kernel.L5724
import Conway.Z11Kernel.L5725
import Conway.Z11Kernel.L5726
import Conway.Z11Kernel.E5727

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5723 : rowOpen [2015584] 8 586226 3 9 [3] = true := by
  decide +kernel

theorem step_5723_0 : step 0 [2015584] 8 586226 3 9 5 [3] = some (9, 586226, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5723_1 : step 1 [2015584] 8 586226 3 9 5 [3] = some (9, 2265842, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5723_2 : step 2 [2015584] 8 586226 3 9 5 [3] = some (9, 3945458, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_5723_3 : step 3 [2015584] 8 586226 3 9 5 [3] = some (9, 5625074, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5723_4 : step 4 [2015584] 8 586226 3 9 5 [3] = none := by
  decide +kernel

theorem step_5723_5 : step 5 [2015584] 8 586226 3 9 5 [3] = none := by
  decide +kernel

theorem shape_5723 : search 183 [2015584] 8 586226 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 586226 3 9 5 9 [3] ++ search 182 [2015584] 9 2265842 2 8 5 9 [2]) ++ search 182 [2015584] 9 3945458 1 5 5 9 [1]) ++ search 182 [2015584] 9 5625074 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5723]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5723_0, step_5723_1, step_5723_2, step_5723_3, step_5723_4, step_5723_5]

theorem empty_5723 : search 183 [2015584] 8 586226 3 9 5 9 [3] = [] := by
  rw [shape_5723]
  rw [leaf_5724, leaf_5725, leaf_5726, empty_5727]
  rfl
