import Conway.Z11Kernel
import Conway.Z11Kernel.L2010
import Conway.Z11Kernel.E2011
import Conway.Z11Kernel.L2370

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2009 : rowOpen [] 4 530 4 4 [] = true := by
  decide +kernel

theorem step_2009_0 : step 0 [] 4 530 4 4 2 [] = some (5, 530, 4, 4, 0, []) := by
  decide +kernel

theorem step_2009_1 : step 1 [] 4 530 4 4 2 [] = some (5, 1826, 3, 3, 1, []) := by
  decide +kernel

theorem step_2009_2 : step 2 [] 4 530 4 4 2 [] = some (5, 3122, 2, 0, 2, []) := by
  decide +kernel

theorem step_2009_3 : step 3 [] 4 530 4 4 2 [] = none := by
  decide +kernel

theorem step_2009_4 : step 4 [] 4 530 4 4 2 [] = none := by
  decide +kernel

theorem step_2009_5 : step 5 [] 4 530 4 4 2 [] = none := by
  decide +kernel

theorem shape_2009 : search 196 [] 4 530 4 4 2 9 [] =
    (((((search 195 [] 5 530 4 4 0 9 [] ++ search 195 [] 5 1826 3 3 1 9 []) ++ search 195 [] 5 3122 2 0 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2009]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2009_0, step_2009_1, step_2009_2, step_2009_3, step_2009_4, step_2009_5]

theorem empty_2009 : search 196 [] 4 530 4 4 2 9 [] = [] := by
  rw [shape_2009]
  rw [leaf_2010, empty_2011, leaf_2370]
  rfl
