import Conway.Z11Kernel
import Conway.Z11Kernel.L6549
import Conway.Z11Kernel.L6550
import Conway.Z11Kernel.E6551

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6548 : rowOpen [2015584] 7 27650 4 8 [4] = true := by
  decide +kernel

theorem step_6548_0 : step 0 [2015584] 7 27650 4 8 5 [4] = some (8, 27650, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_6548_1 : step 1 [2015584] 7 27650 4 8 5 [4] = some (8, 307586, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_6548_2 : step 2 [2015584] 7 27650 4 8 5 [4] = some (8, 587522, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6548_3 : step 3 [2015584] 7 27650 4 8 5 [4] = none := by
  decide +kernel

theorem step_6548_4 : step 4 [2015584] 7 27650 4 8 5 [4] = none := by
  decide +kernel

theorem step_6548_5 : step 5 [2015584] 7 27650 4 8 5 [4] = none := by
  decide +kernel

theorem shape_6548 : search 184 [2015584] 7 27650 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 27650 4 8 5 9 [4] ++ search 183 [2015584] 8 307586 3 7 5 9 [3]) ++ search 183 [2015584] 8 587522 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6548]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6548_0, step_6548_1, step_6548_2, step_6548_3, step_6548_4, step_6548_5]

theorem empty_6548 : search 184 [2015584] 7 27650 4 8 5 9 [4] = [] := by
  rw [shape_6548]
  rw [leaf_6549, leaf_6550, empty_6551]
  rfl
