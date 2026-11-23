import Conway.Z11Kernel
import Conway.Z11Kernel.L5699
import Conway.Z11Kernel.L5700
import Conway.Z11Kernel.L5701
import Conway.Z11Kernel.E5702

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5698 : rowOpen [2015584, 2164754] 8 858386 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5698_0 : step 0 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = some (9, 858386, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5698_1 : step 1 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = some (9, 2538002, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5698_2 : step 2 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = some (9, 4217618, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5698_3 : step 3 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = some (9, 5897234, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5698_4 : step 4 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5698_5 : step 5 [2015584, 2164754] 8 858386 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5698 : search 175 [2015584, 2164754] 8 858386 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2164754] 9 858386 3 9 5 9 [3, 3] ++ search 174 [2015584, 2164754] 9 2538002 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2164754] 9 4217618 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2164754] 9 5897234 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5698]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5698_0, step_5698_1, step_5698_2, step_5698_3, step_5698_4, step_5698_5]

theorem empty_5698 : search 175 [2015584, 2164754] 8 858386 3 9 5 9 [3, 3] = [] := by
  rw [shape_5698]
  rw [leaf_5699, leaf_5700, leaf_5701, empty_5702]
  rfl
