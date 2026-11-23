import Conway.Z11Kernel
import Conway.Z11Kernel.L4201
import Conway.Z11Kernel.L4202
import Conway.Z11Kernel.E4203
import Conway.Z11Kernel.L4215

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4200 : rowOpen [2015584, 5987954] 5 5618 6 10 [6, 14] = true := by
  decide +kernel

theorem step_4200_0 : step 0 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = some (6, 5618, 6, 10, 5, [6, 14]) := by
  decide +kernel

theorem step_4200_1 : step 1 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = some (6, 13394, 5, 9, 5, [5, 12]) := by
  decide +kernel

theorem step_4200_2 : step 2 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = some (6, 21170, 4, 6, 5, [4, 10]) := by
  decide +kernel

theorem step_4200_3 : step 3 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = some (6, 28946, 3, 1, 5, [3, 8]) := by
  decide +kernel

theorem step_4200_4 : step 4 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem step_4200_5 : step 5 [2015584, 5987954] 5 5618 6 10 5 [6, 14] = none := by
  decide +kernel

theorem shape_4200 : search 178 [2015584, 5987954] 5 5618 6 10 5 9 [6, 14] =
    (((((search 177 [2015584, 5987954] 6 5618 6 10 5 9 [6, 14] ++ search 177 [2015584, 5987954] 6 13394 5 9 5 9 [5, 12]) ++ search 177 [2015584, 5987954] 6 21170 4 6 5 9 [4, 10]) ++ search 177 [2015584, 5987954] 6 28946 3 1 5 9 [3, 8]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4200]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4200_0, step_4200_1, step_4200_2, step_4200_3, step_4200_4, step_4200_5]

theorem empty_4200 : search 178 [2015584, 5987954] 5 5618 6 10 5 9 [6, 14] = [] := by
  rw [shape_4200]
  rw [leaf_4201, leaf_4202, empty_4203, leaf_4215]
  rfl
