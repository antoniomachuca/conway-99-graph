import Conway.Z11Kernel
import Conway.Z11Kernel.L4854
import Conway.Z11Kernel.L4855
import Conway.Z11Kernel.L4856
import Conway.Z11Kernel.E4857
import Conway.Z11Kernel.L4877
import Conway.Z11Kernel.L4878

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4853 : rowOpen [2015584, 2443394] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_4853_0 : step 0 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4853_1 : step 1 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_4853_2 : step 2 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 12]) := by
  decide +kernel

theorem step_4853_3 : step 3 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4853_4 : step 4 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 10]) := by
  decide +kernel

theorem step_4853_5 : step 5 [2015584, 2443394] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 9]) := by
  decide +kernel

theorem shape_4853 : search 179 [2015584, 2443394] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 2443394] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 2443394] 5 1730 9 25 5 9 [9, 13]) ++ search 178 [2015584, 2443394] 5 3026 8 22 5 9 [8, 12]) ++ search 178 [2015584, 2443394] 5 4322 7 17 5 9 [7, 11]) ++ search 178 [2015584, 2443394] 5 5618 6 10 5 9 [6, 10]) ++ search 178 [2015584, 2443394] 5 6914 5 1 5 9 [5, 9]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4853]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4853_0, step_4853_1, step_4853_2, step_4853_3, step_4853_4, step_4853_5]

theorem empty_4853 : search 179 [2015584, 2443394] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_4853]
  rw [leaf_4854, leaf_4855, leaf_4856, empty_4857, leaf_4877, leaf_4878]
  rfl
