import Conway.Z11Kernel
import Conway.Z11Kernel.L628
import Conway.Z11Kernel.L629
import Conway.Z11Kernel.E630

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_627 : rowOpen [] 4 774 5 7 [] = true := by
  decide +kernel

theorem step_627_0 : step 0 [] 4 774 5 7 3 [] = some (5, 774, 5, 7, 0, []) := by
  decide +kernel

theorem step_627_1 : step 1 [] 4 774 5 7 3 [] = some (5, 2070, 4, 6, 1, []) := by
  decide +kernel

theorem step_627_2 : step 2 [] 4 774 5 7 3 [] = some (5, 3366, 3, 3, 2, []) := by
  decide +kernel

theorem step_627_3 : step 3 [] 4 774 5 7 3 [] = none := by
  decide +kernel

theorem step_627_4 : step 4 [] 4 774 5 7 3 [] = none := by
  decide +kernel

theorem step_627_5 : step 5 [] 4 774 5 7 3 [] = none := by
  decide +kernel

theorem shape_627 : search 196 [] 4 774 5 7 3 9 [] =
    (((((search 195 [] 5 774 5 7 0 9 [] ++ search 195 [] 5 2070 4 6 1 9 []) ++ search 195 [] 5 3366 3 3 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_627]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_627_0, step_627_1, step_627_2, step_627_3, step_627_4, step_627_5]

theorem empty_627 : search 196 [] 4 774 5 7 3 9 [] = [] := by
  rw [shape_627]
  rw [leaf_628, leaf_629, empty_630]
  rfl
