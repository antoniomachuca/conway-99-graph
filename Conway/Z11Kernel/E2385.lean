import Conway.Z11Kernel
import Conway.Z11Kernel.L2386
import Conway.Z11Kernel.E2387

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2385 : rowOpen [] 6 9376 3 3 [] = true := by
  decide +kernel

theorem step_2385_0 : step 0 [] 6 9376 3 3 1 [] = some (7, 9376, 3, 3, 0, []) := by
  decide +kernel

theorem step_2385_1 : step 1 [] 6 9376 3 3 1 [] = some (7, 56032, 2, 2, 1, []) := by
  decide +kernel

theorem step_2385_2 : step 2 [] 6 9376 3 3 1 [] = none := by
  decide +kernel

theorem step_2385_3 : step 3 [] 6 9376 3 3 1 [] = none := by
  decide +kernel

theorem step_2385_4 : step 4 [] 6 9376 3 3 1 [] = none := by
  decide +kernel

theorem step_2385_5 : step 5 [] 6 9376 3 3 1 [] = none := by
  decide +kernel

theorem shape_2385 : search 194 [] 6 9376 3 3 1 9 [] =
    (((((search 193 [] 7 9376 3 3 0 9 [] ++ search 193 [] 7 56032 2 2 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2385]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2385_0, step_2385_1, step_2385_2, step_2385_3, step_2385_4, step_2385_5]

theorem empty_2385 : search 194 [] 6 9376 3 3 1 9 [] = [] := by
  rw [shape_2385]
  rw [leaf_2386, empty_2387]
  rfl
