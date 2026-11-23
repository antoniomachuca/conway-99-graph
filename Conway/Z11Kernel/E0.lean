import Conway.Z11Kernel
import Conway.Z11Kernel.E1
import Conway.Z11Kernel.E1584
import Conway.Z11Kernel.E2373

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_0 : rowOpen [] 0 0 14 34 [] = true := by
  decide +kernel

theorem step_0_0 : step 0 [] 0 0 14 34 5 [] = some (1, 0, 14, 34, 5, []) := by
  decide +kernel

theorem step_0_1 : step 1 [] 0 0 14 34 5 [] = none := by
  decide +kernel

theorem step_0_2 : step 2 [] 0 0 14 34 5 [] = some (1, 2, 12, 28, 5, []) := by
  decide +kernel

theorem step_0_3 : step 3 [] 0 0 14 34 5 [] = none := by
  decide +kernel

theorem step_0_4 : step 4 [] 0 0 14 34 5 [] = some (1, 4, 10, 14, 5, []) := by
  decide +kernel

theorem step_0_5 : step 5 [] 0 0 14 34 5 [] = none := by
  decide +kernel

theorem shape_0 : search 200 [] 0 0 14 34 5 9 [] =
    (((((search 199 [] 1 0 14 34 5 9 [] ++ []) ++ search 199 [] 1 2 12 28 5 9 []) ++ []) ++ search 199 [] 1 4 10 14 5 9 []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (0 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_0]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_0_0, step_0_1, step_0_2, step_0_3, step_0_4, step_0_5]

theorem empty_0 : search 200 [] 0 0 14 34 5 9 [] = [] := by
  rw [shape_0]
  rw [empty_1, empty_1584, empty_2373]
  rfl
