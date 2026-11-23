import Conway.Z11Kernel
import Conway.Z11Kernel.L4196
import Conway.Z11Kernel.L4197
import Conway.Z11Kernel.L4198
import Conway.Z11Kernel.L4199
import Conway.Z11Kernel.E4200
import Conway.Z11Kernel.L4216

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4195 : rowOpen [2015584, 5987954] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_4195_0 : step 0 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4195_1 : step 1 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 14]) := by
  decide +kernel

theorem step_4195_2 : step 2 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 14]) := by
  decide +kernel

theorem step_4195_3 : step 3 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 14]) := by
  decide +kernel

theorem step_4195_4 : step 4 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 14]) := by
  decide +kernel

theorem step_4195_5 : step 5 [2015584, 5987954] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 14]) := by
  decide +kernel

theorem shape_4195 : search 179 [2015584, 5987954] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 5987954] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 5987954] 5 1730 9 25 5 9 [9, 14]) ++ search 178 [2015584, 5987954] 5 3026 8 22 5 9 [8, 14]) ++ search 178 [2015584, 5987954] 5 4322 7 17 5 9 [7, 14]) ++ search 178 [2015584, 5987954] 5 5618 6 10 5 9 [6, 14]) ++ search 178 [2015584, 5987954] 5 6914 5 1 5 9 [5, 14]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4195]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4195_0, step_4195_1, step_4195_2, step_4195_3, step_4195_4, step_4195_5]

theorem empty_4195 : search 179 [2015584, 5987954] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_4195]
  rw [leaf_4196, leaf_4197, leaf_4198, leaf_4199, empty_4200, leaf_4216]
  rfl
