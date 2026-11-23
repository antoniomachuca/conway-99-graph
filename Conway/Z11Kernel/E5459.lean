import Conway.Z11Kernel
import Conway.Z11Kernel.L5460
import Conway.Z11Kernel.L5461
import Conway.Z11Kernel.L5462
import Conway.Z11Kernel.E5463

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5459 : rowOpen [2015584] 8 858386 3 9 [3] = true := by
  decide +kernel

theorem step_5459_0 : step 0 [2015584] 8 858386 3 9 5 [3] = some (9, 858386, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5459_1 : step 1 [2015584] 8 858386 3 9 5 [3] = some (9, 2538002, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5459_2 : step 2 [2015584] 8 858386 3 9 5 [3] = some (9, 4217618, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_5459_3 : step 3 [2015584] 8 858386 3 9 5 [3] = some (9, 5897234, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5459_4 : step 4 [2015584] 8 858386 3 9 5 [3] = none := by
  decide +kernel

theorem step_5459_5 : step 5 [2015584] 8 858386 3 9 5 [3] = none := by
  decide +kernel

theorem shape_5459 : search 183 [2015584] 8 858386 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 858386 3 9 5 9 [3] ++ search 182 [2015584] 9 2538002 2 8 5 9 [2]) ++ search 182 [2015584] 9 4217618 1 5 5 9 [1]) ++ search 182 [2015584] 9 5897234 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5459]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5459_0, step_5459_1, step_5459_2, step_5459_3, step_5459_4, step_5459_5]

theorem empty_5459 : search 183 [2015584] 8 858386 3 9 5 9 [3] = [] := by
  rw [shape_5459]
  rw [leaf_5460, leaf_5461, leaf_5462, empty_5463]
  rfl
