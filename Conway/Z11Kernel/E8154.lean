import Conway.Z11Kernel
import Conway.Z11Kernel.L8155
import Conway.Z11Kernel.L8156
import Conway.Z11Kernel.L8157
import Conway.Z11Kernel.L8158
import Conway.Z11Kernel.E8159
import Conway.Z11Kernel.L8179

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8154 : rowOpen [2015584, 4016954] 5 1514 10 28 [10, 12] = true := by
  decide +kernel

theorem step_8154_0 : step 0 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8154_1 : step 1 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 9290, 9, 27, 5, [9, 12]) := by
  decide +kernel

theorem step_8154_2 : step 2 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 17066, 8, 24, 5, [8, 12]) := by
  decide +kernel

theorem step_8154_3 : step 3 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 24842, 7, 19, 5, [7, 12]) := by
  decide +kernel

theorem step_8154_4 : step 4 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 32618, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_8154_5 : step 5 [2015584, 4016954] 5 1514 10 28 5 [10, 12] = some (6, 40394, 5, 3, 5, [5, 12]) := by
  decide +kernel

theorem shape_8154 : search 178 [2015584, 4016954] 5 1514 10 28 5 9 [10, 12] =
    (((((search 177 [2015584, 4016954] 6 1514 10 28 5 9 [10, 12] ++ search 177 [2015584, 4016954] 6 9290 9 27 5 9 [9, 12]) ++ search 177 [2015584, 4016954] 6 17066 8 24 5 9 [8, 12]) ++ search 177 [2015584, 4016954] 6 24842 7 19 5 9 [7, 12]) ++ search 177 [2015584, 4016954] 6 32618 6 12 5 9 [6, 12]) ++ search 177 [2015584, 4016954] 6 40394 5 3 5 9 [5, 12]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8154]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8154_0, step_8154_1, step_8154_2, step_8154_3, step_8154_4, step_8154_5]

theorem empty_8154 : search 178 [2015584, 4016954] 5 1514 10 28 5 9 [10, 12] = [] := by
  rw [shape_8154]
  rw [leaf_8155, leaf_8156, leaf_8157, leaf_8158, empty_8159, leaf_8179]
  rfl
