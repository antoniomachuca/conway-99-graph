import Conway.Z11Kernel
import Conway.Z11Kernel.L550
import Conway.Z11Kernel.L551
import Conway.Z11Kernel.L552
import Conway.Z11Kernel.E553

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_549 : rowOpen [112014] 8 17331 3 9 [0] = true := by
  decide +kernel

theorem step_549_0 : step 0 [112014] 8 17331 3 9 5 [0] = some (9, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_549_1 : step 1 [112014] 8 17331 3 9 5 [0] = some (9, 1696947, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_549_2 : step 2 [112014] 8 17331 3 9 5 [0] = some (9, 3376563, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_549_3 : step 3 [112014] 8 17331 3 9 5 [0] = some (9, 5056179, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_549_4 : step 4 [112014] 8 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_549_5 : step 5 [112014] 8 17331 3 9 5 [0] = none := by
  decide +kernel

theorem shape_549 : search 183 [112014] 8 17331 3 9 5 9 [0] =
    (((((search 182 [112014] 9 17331 3 9 5 9 [0] ++ search 182 [112014] 9 1696947 2 8 5 9 [0]) ++ search 182 [112014] 9 3376563 1 5 5 9 [0]) ++ search 182 [112014] 9 5056179 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_549]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_549_0, step_549_1, step_549_2, step_549_3, step_549_4, step_549_5]

theorem empty_549 : search 183 [112014] 8 17331 3 9 5 9 [0] = [] := by
  rw [shape_549]
  rw [leaf_550, leaf_551, leaf_552, empty_553]
  rfl
