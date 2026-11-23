import Conway.Z11Kernel
import Conway.Z11Kernel.L2012
import Conway.Z11Kernel.E2013

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2011 : rowOpen [] 5 1826 3 3 [] = true := by
  decide +kernel

theorem step_2011_0 : step 0 [] 5 1826 3 3 1 [] = some (6, 1826, 3, 3, 0, []) := by
  decide +kernel

theorem step_2011_1 : step 1 [] 5 1826 3 3 1 [] = some (6, 9602, 2, 2, 1, []) := by
  decide +kernel

theorem step_2011_2 : step 2 [] 5 1826 3 3 1 [] = none := by
  decide +kernel

theorem step_2011_3 : step 3 [] 5 1826 3 3 1 [] = none := by
  decide +kernel

theorem step_2011_4 : step 4 [] 5 1826 3 3 1 [] = none := by
  decide +kernel

theorem step_2011_5 : step 5 [] 5 1826 3 3 1 [] = none := by
  decide +kernel

theorem shape_2011 : search 195 [] 5 1826 3 3 1 9 [] =
    (((((search 194 [] 6 1826 3 3 0 9 [] ++ search 194 [] 6 9602 2 2 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2011]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2011_0, step_2011_1, step_2011_2, step_2011_3, step_2011_4, step_2011_5]

theorem empty_2011 : search 195 [] 5 1826 3 3 1 9 [] = [] := by
  rw [shape_2011]
  rw [leaf_2012, empty_2013]
  rfl
