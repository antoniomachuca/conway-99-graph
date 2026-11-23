import Conway.Z11Kernel
import Conway.Z11Kernel.L6054
import Conway.Z11Kernel.L6055
import Conway.Z11Kernel.E6056
import Conway.Z11Kernel.L6077
import Conway.Z11Kernel.L6078
import Conway.Z11Kernel.L6079

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6053 : rowOpen [2015584, 2320274] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6053_0 : step 0 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6053_1 : step 1 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_6053_2 : step 2 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6053_3 : step 3 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_6053_4 : step 4 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_6053_5 : step 5 [2015584, 2320274] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_6053 : search 179 [2015584, 2320274] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 2320274] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 2320274] 5 1730 9 25 5 9 [9, 12]) ++ search 178 [2015584, 2320274] 5 3026 8 22 5 9 [8, 10]) ++ search 178 [2015584, 2320274] 5 4322 7 17 5 9 [7, 8]) ++ search 178 [2015584, 2320274] 5 5618 6 10 5 9 [6, 6]) ++ search 178 [2015584, 2320274] 5 6914 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6053]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6053_0, step_6053_1, step_6053_2, step_6053_3, step_6053_4, step_6053_5]

theorem empty_6053 : search 179 [2015584, 2320274] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6053]
  rw [leaf_6054, leaf_6055, empty_6056, leaf_6077, leaf_6078, leaf_6079]
  rfl
