import Conway.Z11Kernel
import Conway.Z11Kernel.L8160
import Conway.Z11Kernel.L8161
import Conway.Z11Kernel.E8162
import Conway.Z11Kernel.L8178

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8159 : rowOpen [2015584, 4016954] 6 32618 6 12 [6, 12] = true := by
  decide +kernel

theorem step_8159_0 : step 0 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = some (7, 32618, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_8159_1 : step 1 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = some (7, 79274, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_8159_2 : step 2 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = some (7, 125930, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_8159_3 : step 3 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = some (7, 172586, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_8159_4 : step 4 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_8159_5 : step 5 [2015584, 4016954] 6 32618 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_8159 : search 177 [2015584, 4016954] 6 32618 6 12 5 9 [6, 12] =
    (((((search 176 [2015584, 4016954] 7 32618 6 12 5 9 [6, 12] ++ search 176 [2015584, 4016954] 7 79274 5 11 5 9 [5, 10]) ++ search 176 [2015584, 4016954] 7 125930 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4016954] 7 172586 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8159]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8159_0, step_8159_1, step_8159_2, step_8159_3, step_8159_4, step_8159_5]

theorem empty_8159 : search 177 [2015584, 4016954] 6 32618 6 12 5 9 [6, 12] = [] := by
  rw [shape_8159]
  rw [leaf_8160, leaf_8161, empty_8162, leaf_8178]
  rfl
