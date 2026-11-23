import Conway.Z11Kernel
import Conway.Z11Kernel.L2390
import Conway.Z11Kernel.E2391

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2389 : rowOpen [] 8 335968 1 1 [] = true := by
  decide +kernel

theorem step_2389_0 : step 0 [] 8 335968 1 1 1 [] = some (9, 335968, 1, 1, 0, []) := by
  decide +kernel

theorem step_2389_1 : step 1 [] 8 335968 1 1 1 [] = some (9, 2015584, 0, 0, 1, []) := by
  decide +kernel

theorem step_2389_2 : step 2 [] 8 335968 1 1 1 [] = none := by
  decide +kernel

theorem step_2389_3 : step 3 [] 8 335968 1 1 1 [] = none := by
  decide +kernel

theorem step_2389_4 : step 4 [] 8 335968 1 1 1 [] = none := by
  decide +kernel

theorem step_2389_5 : step 5 [] 8 335968 1 1 1 [] = none := by
  decide +kernel

theorem shape_2389 : search 192 [] 8 335968 1 1 1 9 [] =
    (((((search 191 [] 9 335968 1 1 0 9 [] ++ search 191 [] 9 2015584 0 0 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2389]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2389_0, step_2389_1, step_2389_2, step_2389_3, step_2389_4, step_2389_5]

theorem empty_2389 : search 192 [] 8 335968 1 1 1 9 [] = [] := by
  rw [shape_2389]
  rw [leaf_2390, empty_2391]
  rfl
