import Conway.Z11Kernel
import Conway.Z11Kernel.L2651
import Conway.Z11Kernel.L2652
import Conway.Z11Kernel.L2653
import Conway.Z11Kernel.E2654
import Conway.Z11Kernel.L2697

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2650 : rowOpen [2015584] 7 149258 6 18 [6] = true := by
  decide +kernel

theorem step_2650_0 : step 0 [2015584] 7 149258 6 18 5 [6] = some (8, 149258, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2650_1 : step 1 [2015584] 7 149258 6 18 5 [6] = some (8, 429194, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_2650_2 : step 2 [2015584] 7 149258 6 18 5 [6] = some (8, 709130, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_2650_3 : step 3 [2015584] 7 149258 6 18 5 [6] = some (8, 989066, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2650_4 : step 4 [2015584] 7 149258 6 18 5 [6] = some (8, 1269002, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_2650_5 : step 5 [2015584] 7 149258 6 18 5 [6] = none := by
  decide +kernel

theorem shape_2650 : search 184 [2015584] 7 149258 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 149258 6 18 5 9 [6] ++ search 183 [2015584] 8 429194 5 17 5 9 [5]) ++ search 183 [2015584] 8 709130 4 14 5 9 [4]) ++ search 183 [2015584] 8 989066 3 9 5 9 [3]) ++ search 183 [2015584] 8 1269002 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2650]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2650_0, step_2650_1, step_2650_2, step_2650_3, step_2650_4, step_2650_5]

theorem empty_2650 : search 184 [2015584] 7 149258 6 18 5 9 [6] = [] := by
  rw [shape_2650]
  rw [leaf_2651, leaf_2652, leaf_2653, empty_2654, leaf_2697]
  rfl
