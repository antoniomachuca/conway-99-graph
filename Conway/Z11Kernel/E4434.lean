import Conway.Z11Kernel
import Conway.Z11Kernel.L4435
import Conway.Z11Kernel.E4436
import Conway.Z11Kernel.L4456
import Conway.Z11Kernel.L4457

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4434 : rowOpen [2015584, 4082834] 5 5618 6 10 [6, 14] = true := by
  decide +kernel

theorem step_4434_0 : step 0 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = some (6, 5618, 6, 10, 5, [6, 14]) := by
  decide +kernel

theorem step_4434_1 : step 1 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = some (6, 13394, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_4434_2 : step 2 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = some (6, 21170, 4, 6, 5, [4, 8]) := by
  decide +kernel

theorem step_4434_3 : step 3 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = some (6, 28946, 3, 1, 5, [3, 5]) := by
  decide +kernel

theorem step_4434_4 : step 4 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem step_4434_5 : step 5 [2015584, 4082834] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem shape_4434 : search 178 [2015584, 4082834] 5 5618 6 10 5 9 [6, 14] =
    (((((search 177 [2015584, 4082834] 6 5618 6 10 5 9 [6, 14] ++ search 177 [2015584, 4082834] 6 13394 5 9 5 9 [5, 11]) ++ search 177 [2015584, 4082834] 6 21170 4 6 5 9 [4, 8]) ++ search 177 [2015584, 4082834] 6 28946 3 1 5 9 [3, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4434]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4434_0, step_4434_1, step_4434_2, step_4434_3, step_4434_4, step_4434_5]

theorem empty_4434 : search 178 [2015584, 4082834] 5 5618 6 10 5 9 [6, 14] = [] := by
  rw [shape_4434]
  rw [leaf_4435, empty_4436, leaf_4456, leaf_4457]
  rfl
