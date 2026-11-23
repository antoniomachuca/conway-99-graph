import Conway.Z11Kernel
import Conway.Z11Kernel.L2382
import Conway.Z11Kernel.E2383

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2381 : rowOpen [] 4 304 5 5 [] = true := by
  decide +kernel

theorem step_2381_0 : step 0 [] 4 304 5 5 1 [] = some (5, 304, 5, 5, 0, []) := by
  decide +kernel

theorem step_2381_1 : step 1 [] 4 304 5 5 1 [] = some (5, 1600, 4, 4, 1, []) := by
  decide +kernel

theorem step_2381_2 : step 2 [] 4 304 5 5 1 [] = none := by
  decide +kernel

theorem step_2381_3 : step 3 [] 4 304 5 5 1 [] = none := by
  decide +kernel

theorem step_2381_4 : step 4 [] 4 304 5 5 1 [] = none := by
  decide +kernel

theorem step_2381_5 : step 5 [] 4 304 5 5 1 [] = none := by
  decide +kernel

theorem shape_2381 : search 196 [] 4 304 5 5 1 9 [] =
    (((((search 195 [] 5 304 5 5 0 9 [] ++ search 195 [] 5 1600 4 4 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2381]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2381_0, step_2381_1, step_2381_2, step_2381_3, step_2381_4, step_2381_5]

theorem empty_2381 : search 196 [] 4 304 5 5 1 9 [] = [] := by
  rw [shape_2381]
  rw [leaf_2382, empty_2383]
  rfl
