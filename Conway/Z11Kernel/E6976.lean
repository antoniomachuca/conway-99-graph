import Conway.Z11Kernel
import Conway.Z11Kernel.L6977
import Conway.Z11Kernel.L6978
import Conway.Z11Kernel.E6979
import Conway.Z11Kernel.E7027

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6976 : rowOpen [2015584] 7 109514 5 13 [5] = true := by
  decide +kernel

theorem step_6976_0 : step 0 [2015584] 7 109514 5 13 5 [5] = some (8, 109514, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6976_1 : step 1 [2015584] 7 109514 5 13 5 [5] = some (8, 389450, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_6976_2 : step 2 [2015584] 7 109514 5 13 5 [5] = some (8, 669386, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6976_3 : step 3 [2015584] 7 109514 5 13 5 [5] = some (8, 949322, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6976_4 : step 4 [2015584] 7 109514 5 13 5 [5] = none := by
  decide +kernel

theorem step_6976_5 : step 5 [2015584] 7 109514 5 13 5 [5] = none := by
  decide +kernel

theorem shape_6976 : search 184 [2015584] 7 109514 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 109514 5 13 5 9 [5] ++ search 183 [2015584] 8 389450 4 12 5 9 [4]) ++ search 183 [2015584] 8 669386 3 9 5 9 [3]) ++ search 183 [2015584] 8 949322 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6976]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6976_0, step_6976_1, step_6976_2, step_6976_3, step_6976_4, step_6976_5]

theorem empty_6976 : search 184 [2015584] 7 109514 5 13 5 9 [5] = [] := by
  rw [shape_6976]
  rw [leaf_6977, leaf_6978, empty_6979, empty_7027]
  rfl
