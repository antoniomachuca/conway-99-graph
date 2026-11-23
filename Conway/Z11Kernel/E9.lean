import Conway.Z11Kernel
import Conway.Z11Kernel.L10
import Conway.Z11Kernel.L11
import Conway.Z11Kernel.E12
import Conway.Z11Kernel.E627

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_9 : rowOpen [] 3 126 8 16 [] = true := by
  decide +kernel

theorem step_9_0 : step 0 [] 3 126 8 16 3 [] = some (4, 126, 8, 16, 0, []) := by
  decide +kernel

theorem step_9_1 : step 1 [] 3 126 8 16 3 [] = some (4, 342, 7, 15, 1, []) := by
  decide +kernel

theorem step_9_2 : step 2 [] 3 126 8 16 3 [] = some (4, 558, 6, 12, 2, []) := by
  decide +kernel

theorem step_9_3 : step 3 [] 3 126 8 16 3 [] = some (4, 774, 5, 7, 3, []) := by
  decide +kernel

theorem step_9_4 : step 4 [] 3 126 8 16 3 [] = none := by
  decide +kernel

theorem step_9_5 : step 5 [] 3 126 8 16 3 [] = none := by
  decide +kernel

theorem shape_9 : search 197 [] 3 126 8 16 3 9 [] =
    (((((search 196 [] 4 126 8 16 0 9 [] ++ search 196 [] 4 342 7 15 1 9 []) ++ search 196 [] 4 558 6 12 2 9 []) ++ search 196 [] 4 774 5 7 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_9]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_9_0, step_9_1, step_9_2, step_9_3, step_9_4, step_9_5]

theorem empty_9 : search 197 [] 3 126 8 16 3 9 [] = [] := by
  rw [shape_9]
  rw [leaf_10, leaf_11, empty_12, empty_627]
  rfl
