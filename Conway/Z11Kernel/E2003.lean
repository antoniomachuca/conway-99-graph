import Conway.Z11Kernel
import Conway.Z11Kernel.L2004
import Conway.Z11Kernel.L2005
import Conway.Z11Kernel.E2006
import Conway.Z11Kernel.L2371

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2003 : rowOpen [] 2 26 8 12 [] = true := by
  decide +kernel

theorem step_2003_0 : step 0 [] 2 26 8 12 4 [] = some (3, 26, 8, 12, 0, []) := by
  decide +kernel

theorem step_2003_1 : step 1 [] 2 26 8 12 4 [] = some (3, 62, 7, 11, 1, []) := by
  decide +kernel

theorem step_2003_2 : step 2 [] 2 26 8 12 4 [] = some (3, 98, 6, 8, 2, []) := by
  decide +kernel

theorem step_2003_3 : step 3 [] 2 26 8 12 4 [] = some (3, 134, 5, 3, 3, []) := by
  decide +kernel

theorem step_2003_4 : step 4 [] 2 26 8 12 4 [] = none := by
  decide +kernel

theorem step_2003_5 : step 5 [] 2 26 8 12 4 [] = none := by
  decide +kernel

theorem shape_2003 : search 198 [] 2 26 8 12 4 9 [] =
    (((((search 197 [] 3 26 8 12 0 9 [] ++ search 197 [] 3 62 7 11 1 9 []) ++ search 197 [] 3 98 6 8 2 9 []) ++ search 197 [] 3 134 5 3 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2003]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2003_0, step_2003_1, step_2003_2, step_2003_3, step_2003_4, step_2003_5]

theorem empty_2003 : search 198 [] 2 26 8 12 4 9 [] = [] := by
  rw [shape_2003]
  rw [leaf_2004, leaf_2005, empty_2006, leaf_2371]
  rfl
