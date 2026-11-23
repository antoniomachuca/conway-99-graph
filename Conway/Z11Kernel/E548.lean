import Conway.Z11Kernel
import Conway.Z11Kernel.E549
import Conway.Z11Kernel.L558
import Conway.Z11Kernel.L559
import Conway.Z11Kernel.L560

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_548 : rowOpen [112014] 7 17331 3 9 [0] = true := by
  decide +kernel

theorem step_548_0 : step 0 [112014] 7 17331 3 9 5 [0] = some (8, 17331, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_548_1 : step 1 [112014] 7 17331 3 9 5 [0] = some (8, 297267, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_548_2 : step 2 [112014] 7 17331 3 9 5 [0] = some (8, 577203, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_548_3 : step 3 [112014] 7 17331 3 9 5 [0] = some (8, 857139, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_548_4 : step 4 [112014] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem step_548_5 : step 5 [112014] 7 17331 3 9 5 [0] = none := by
  decide +kernel

theorem shape_548 : search 184 [112014] 7 17331 3 9 5 9 [0] =
    (((((search 183 [112014] 8 17331 3 9 5 9 [0] ++ search 183 [112014] 8 297267 2 8 5 9 [0]) ++ search 183 [112014] 8 577203 1 5 5 9 [0]) ++ search 183 [112014] 8 857139 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_548]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_548_0, step_548_1, step_548_2, step_548_3, step_548_4, step_548_5]

theorem empty_548 : search 184 [112014] 7 17331 3 9 5 9 [0] = [] := by
  rw [shape_548]
  rw [empty_549, leaf_558, leaf_559, leaf_560]
  rfl
