import Conway.Z11Kernel
import Conway.Z11Kernel.L8654
import Conway.Z11Kernel.E8655
import Conway.Z11Kernel.E8682
import Conway.Z11Kernel.L8720

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8653 : rowOpen [2015584] 6 11234 5 9 [5] = true := by
  decide +kernel

theorem step_8653_0 : step 0 [2015584] 6 11234 5 9 5 [5] = some (7, 11234, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_8653_1 : step 1 [2015584] 6 11234 5 9 5 [5] = some (7, 57890, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8653_2 : step 2 [2015584] 6 11234 5 9 5 [5] = some (7, 104546, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_8653_3 : step 3 [2015584] 6 11234 5 9 5 [5] = some (7, 151202, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_8653_4 : step 4 [2015584] 6 11234 5 9 5 [5] = none := by
  decide +kernel

theorem step_8653_5 : step 5 [2015584] 6 11234 5 9 5 [5] = none := by
  decide +kernel

theorem shape_8653 : search 185 [2015584] 6 11234 5 9 5 9 [5] =
    (((((search 184 [2015584] 7 11234 5 9 5 9 [5] ++ search 184 [2015584] 7 57890 4 8 5 9 [4]) ++ search 184 [2015584] 7 104546 3 5 5 9 [3]) ++ search 184 [2015584] 7 151202 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8653]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8653_0, step_8653_1, step_8653_2, step_8653_3, step_8653_4, step_8653_5]

theorem empty_8653 : search 185 [2015584] 6 11234 5 9 5 9 [5] = [] := by
  rw [shape_8653]
  rw [leaf_8654, empty_8655, empty_8682, leaf_8720]
  rfl
