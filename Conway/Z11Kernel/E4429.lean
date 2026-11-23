import Conway.Z11Kernel
import Conway.Z11Kernel.L4430
import Conway.Z11Kernel.L4431
import Conway.Z11Kernel.L4432
import Conway.Z11Kernel.L4433
import Conway.Z11Kernel.E4434
import Conway.Z11Kernel.L4458

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4429 : rowOpen [2015584, 4082834] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_4429_0 : step 0 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4429_1 : step 1 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 14]) := by
  decide +kernel

theorem step_4429_2 : step 2 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 14]) := by
  decide +kernel

theorem step_4429_3 : step 3 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 14]) := by
  decide +kernel

theorem step_4429_4 : step 4 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 14]) := by
  decide +kernel

theorem step_4429_5 : step 5 [2015584, 4082834] 4 434 10 26 5 [10, 14] = some (5, 6914, 5, 1, 5, [5, 14]) := by
  decide +kernel

theorem shape_4429 : search 179 [2015584, 4082834] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 4082834] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 4082834] 5 1730 9 25 5 9 [9, 14]) ++ search 178 [2015584, 4082834] 5 3026 8 22 5 9 [8, 14]) ++ search 178 [2015584, 4082834] 5 4322 7 17 5 9 [7, 14]) ++ search 178 [2015584, 4082834] 5 5618 6 10 5 9 [6, 14]) ++ search 178 [2015584, 4082834] 5 6914 5 1 5 9 [5, 14]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4429]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4429_0, step_4429_1, step_4429_2, step_4429_3, step_4429_4, step_4429_5]

theorem empty_4429 : search 179 [2015584, 4082834] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_4429]
  rw [leaf_4430, leaf_4431, leaf_4432, leaf_4433, empty_4434, leaf_4458]
  rfl
