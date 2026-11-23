import Conway.Z11Kernel
import Conway.Z11Kernel.L4342
import Conway.Z11Kernel.E4343
import Conway.Z11Kernel.L4357
import Conway.Z11Kernel.L4358

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4341 : rowOpen [2015584, 5715794] 5 5618 6 10 [6, 14] = true := by
  decide +kernel

theorem step_4341_0 : step 0 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = some (6, 5618, 6, 10, 5, [6, 14]) := by
  decide +kernel

theorem step_4341_1 : step 1 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = some (6, 13394, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_4341_2 : step 2 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = some (6, 21170, 4, 6, 5, [4, 8]) := by
  decide +kernel

theorem step_4341_3 : step 3 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = some (6, 28946, 3, 1, 5, [3, 5]) := by
  decide +kernel

theorem step_4341_4 : step 4 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem step_4341_5 : step 5 [2015584, 5715794] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem shape_4341 : search 178 [2015584, 5715794] 5 5618 6 10 5 9 [6, 14] =
    (((((search 177 [2015584, 5715794] 6 5618 6 10 5 9 [6, 14] ++ search 177 [2015584, 5715794] 6 13394 5 9 5 9 [5, 11]) ++ search 177 [2015584, 5715794] 6 21170 4 6 5 9 [4, 8]) ++ search 177 [2015584, 5715794] 6 28946 3 1 5 9 [3, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4341]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4341_0, step_4341_1, step_4341_2, step_4341_3, step_4341_4, step_4341_5]

theorem empty_4341 : search 178 [2015584, 5715794] 5 5618 6 10 5 9 [6, 14] = [] := by
  rw [shape_4341]
  rw [leaf_4342, empty_4343, leaf_4357, leaf_4358]
  rfl
