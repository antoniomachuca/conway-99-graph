import Conway.Z11Kernel
import Conway.Z11Kernel.L3057
import Conway.Z11Kernel.L3058
import Conway.Z11Kernel.L3059
import Conway.Z11Kernel.L3060
import Conway.Z11Kernel.E3061

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3056 : rowOpen [2015584] 8 663770 4 16 [4] = true := by
  decide +kernel

theorem step_3056_0 : step 0 [2015584] 8 663770 4 16 5 [4] = some (9, 663770, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_3056_1 : step 1 [2015584] 8 663770 4 16 5 [4] = some (9, 2343386, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_3056_2 : step 2 [2015584] 8 663770 4 16 5 [4] = some (9, 4023002, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_3056_3 : step 3 [2015584] 8 663770 4 16 5 [4] = some (9, 5702618, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_3056_4 : step 4 [2015584] 8 663770 4 16 5 [4] = some (9, 7382234, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3056_5 : step 5 [2015584] 8 663770 4 16 5 [4] = none := by
  decide +kernel

theorem shape_3056 : search 183 [2015584] 8 663770 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 663770 4 16 5 9 [4] ++ search 182 [2015584] 9 2343386 3 15 5 9 [3]) ++ search 182 [2015584] 9 4023002 2 12 5 9 [2]) ++ search 182 [2015584] 9 5702618 1 7 5 9 [1]) ++ search 182 [2015584] 9 7382234 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3056]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3056_0, step_3056_1, step_3056_2, step_3056_3, step_3056_4, step_3056_5]

theorem empty_3056 : search 183 [2015584] 8 663770 4 16 5 9 [4] = [] := by
  rw [shape_3056]
  rw [leaf_3057, leaf_3058, leaf_3059, leaf_3060, empty_3061]
  rfl
