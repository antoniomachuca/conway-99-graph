import Conway.Z11Kernel
import Conway.Z11Kernel.L2388
import Conway.Z11Kernel.E2389

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2387 : rowOpen [] 7 56032 2 2 [] = true := by
  decide +kernel

theorem step_2387_0 : step 0 [] 7 56032 2 2 1 [] = some (8, 56032, 2, 2, 0, []) := by
  decide +kernel

theorem step_2387_1 : step 1 [] 7 56032 2 2 1 [] = some (8, 335968, 1, 1, 1, []) := by
  decide +kernel

theorem step_2387_2 : step 2 [] 7 56032 2 2 1 [] = none := by
  decide +kernel

theorem step_2387_3 : step 3 [] 7 56032 2 2 1 [] = none := by
  decide +kernel

theorem step_2387_4 : step 4 [] 7 56032 2 2 1 [] = none := by
  decide +kernel

theorem step_2387_5 : step 5 [] 7 56032 2 2 1 [] = none := by
  decide +kernel

theorem shape_2387 : search 193 [] 7 56032 2 2 1 9 [] =
    (((((search 192 [] 8 56032 2 2 0 9 [] ++ search 192 [] 8 335968 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2387]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2387_0, step_2387_1, step_2387_2, step_2387_3, step_2387_4, step_2387_5]

theorem empty_2387 : search 193 [] 7 56032 2 2 1 9 [] = [] := by
  rw [shape_2387]
  rw [leaf_2388, empty_2389]
  rfl
