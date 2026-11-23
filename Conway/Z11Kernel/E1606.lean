import Conway.Z11Kernel
import Conway.Z11Kernel.E1607
import Conway.Z11Kernel.E1648
import Conway.Z11Kernel.E1794
import Conway.Z11Kernel.L1799
import Conway.Z11Kernel.L1800

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1606 : rowOpen [57584] 2 3 11 25 [13] = true := by
  decide +kernel

theorem step_1606_0 : step 0 [57584] 2 3 11 25 5 [13] = some (3, 3, 11, 25, 5, [13]) := by
  decide +kernel

theorem step_1606_1 : step 1 [57584] 2 3 11 25 5 [13] = some (3, 39, 10, 24, 5, [10]) := by
  decide +kernel

theorem step_1606_2 : step 2 [57584] 2 3 11 25 5 [13] = some (3, 75, 9, 21, 5, [7]) := by
  decide +kernel

theorem step_1606_3 : step 3 [57584] 2 3 11 25 5 [13] = some (3, 111, 8, 16, 5, [4]) := by
  decide +kernel

theorem step_1606_4 : step 4 [57584] 2 3 11 25 5 [13] = some (3, 147, 7, 9, 5, [1]) := by
  decide +kernel

theorem step_1606_5 : step 5 [57584] 2 3 11 25 5 [13] = none := by
  decide +kernel

theorem shape_1606 : search 189 [57584] 2 3 11 25 5 9 [13] =
    (((((search 188 [57584] 3 3 11 25 5 9 [13] ++ search 188 [57584] 3 39 10 24 5 9 [10]) ++ search 188 [57584] 3 75 9 21 5 9 [7]) ++ search 188 [57584] 3 111 8 16 5 9 [4]) ++ search 188 [57584] 3 147 7 9 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1606]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1606_0, step_1606_1, step_1606_2, step_1606_3, step_1606_4, step_1606_5]

theorem empty_1606 : search 189 [57584] 2 3 11 25 5 9 [13] = [] := by
  rw [shape_1606]
  rw [empty_1607, empty_1648, empty_1794, leaf_1799, leaf_1800]
  rfl
