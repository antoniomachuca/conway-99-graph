import Conway.Z11Kernel
import Conway.Z11Kernel.E6843
import Conway.Z11Kernel.L6871
import Conway.Z11Kernel.L6872
import Conway.Z11Kernel.L6873

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6842 : rowOpen [2015584, 3706994] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6842_0 : step 0 [2015584, 3706994] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6842_1 : step 1 [2015584, 3706994] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 10]) := by
  decide +kernel

theorem step_6842_2 : step 2 [2015584, 3706994] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 6]) := by
  decide +kernel

theorem step_6842_3 : step 3 [2015584, 3706994] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 2]) := by
  decide +kernel

theorem step_6842_4 : step 4 [2015584, 3706994] 4 434 10 26 5 [10, 14] = none := by
  decide +kernel

theorem step_6842_5 : step 5 [2015584, 3706994] 4 434 10 26 5 [10, 14] = none := by
  decide +kernel

theorem shape_6842 : search 179 [2015584, 3706994] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 3706994] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 3706994] 5 1730 9 25 5 9 [9, 10]) ++ search 178 [2015584, 3706994] 5 3026 8 22 5 9 [8, 6]) ++ search 178 [2015584, 3706994] 5 4322 7 17 5 9 [7, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6842]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6842_0, step_6842_1, step_6842_2, step_6842_3, step_6842_4, step_6842_5]

theorem empty_6842 : search 179 [2015584, 3706994] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6842]
  rw [empty_6843, leaf_6871, leaf_6872, leaf_6873]
  rfl
