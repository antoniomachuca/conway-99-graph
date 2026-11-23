import Conway.Z11Kernel
import Conway.Z11Kernel.L6893
import Conway.Z11Kernel.L6894
import Conway.Z11Kernel.E6895
import Conway.Z11Kernel.L6913
import Conway.Z11Kernel.L6914
import Conway.Z11Kernel.L6915

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6892 : rowOpen [2015584, 2307314] 5 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6892_0 : step 0 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6892_1 : step 1 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 8210, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_6892_2 : step 2 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 15986, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6892_3 : step 3 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 23762, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_6892_4 : step 4 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 31538, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_6892_5 : step 5 [2015584, 2307314] 5 434 10 26 5 [10, 14] = some (6, 39314, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_6892 : search 178 [2015584, 2307314] 5 434 10 26 5 9 [10, 14] =
    (((((search 177 [2015584, 2307314] 6 434 10 26 5 9 [10, 14] ++ search 177 [2015584, 2307314] 6 8210 9 25 5 9 [9, 12]) ++ search 177 [2015584, 2307314] 6 15986 8 22 5 9 [8, 10]) ++ search 177 [2015584, 2307314] 6 23762 7 17 5 9 [7, 8]) ++ search 177 [2015584, 2307314] 6 31538 6 10 5 9 [6, 6]) ++ search 177 [2015584, 2307314] 6 39314 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6892]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6892_0, step_6892_1, step_6892_2, step_6892_3, step_6892_4, step_6892_5]

theorem empty_6892 : search 178 [2015584, 2307314] 5 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6892]
  rw [leaf_6893, leaf_6894, empty_6895, leaf_6913, leaf_6914, leaf_6915]
  rfl
