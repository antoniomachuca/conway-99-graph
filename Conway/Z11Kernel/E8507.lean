import Conway.Z11Kernel
import Conway.Z11Kernel.L8508
import Conway.Z11Kernel.E8509
import Conway.Z11Kernel.L8533
import Conway.Z11Kernel.L8534
import Conway.Z11Kernel.L8535

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8507 : rowOpen [2015584, 2034074] 5 1514 10 28 [10, 12] = true := by
  decide +kernel

theorem step_8507_0 : step 0 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = some (6, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8507_1 : step 1 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = some (6, 9290, 9, 27, 5, [9, 9]) := by
  decide +kernel

theorem step_8507_2 : step 2 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = some (6, 17066, 8, 24, 5, [8, 6]) := by
  decide +kernel

theorem step_8507_3 : step 3 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = some (6, 24842, 7, 19, 5, [7, 3]) := by
  decide +kernel

theorem step_8507_4 : step 4 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = some (6, 32618, 6, 12, 5, [6, 0]) := by
  decide +kernel

theorem step_8507_5 : step 5 [2015584, 2034074] 5 1514 10 28 5 [10, 12] = none := by
  decide +kernel

theorem shape_8507 : search 178 [2015584, 2034074] 5 1514 10 28 5 9 [10, 12] =
    (((((search 177 [2015584, 2034074] 6 1514 10 28 5 9 [10, 12] ++ search 177 [2015584, 2034074] 6 9290 9 27 5 9 [9, 9]) ++ search 177 [2015584, 2034074] 6 17066 8 24 5 9 [8, 6]) ++ search 177 [2015584, 2034074] 6 24842 7 19 5 9 [7, 3]) ++ search 177 [2015584, 2034074] 6 32618 6 12 5 9 [6, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8507]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8507_0, step_8507_1, step_8507_2, step_8507_3, step_8507_4, step_8507_5]

theorem empty_8507 : search 178 [2015584, 2034074] 5 1514 10 28 5 9 [10, 12] = [] := by
  rw [shape_8507]
  rw [leaf_8508, empty_8509, leaf_8533, leaf_8534, leaf_8535]
  rfl
