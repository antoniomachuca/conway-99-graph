import Conway.Z11Kernel
import Conway.Z11Kernel.L2007
import Conway.Z11Kernel.L2008
import Conway.Z11Kernel.E2009

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2006 : rowOpen [] 3 98 6 8 [] = true := by
  decide +kernel

theorem step_2006_0 : step 0 [] 3 98 6 8 2 [] = some (4, 98, 6, 8, 0, []) := by
  decide +kernel

theorem step_2006_1 : step 1 [] 3 98 6 8 2 [] = some (4, 314, 5, 7, 1, []) := by
  decide +kernel

theorem step_2006_2 : step 2 [] 3 98 6 8 2 [] = some (4, 530, 4, 4, 2, []) := by
  decide +kernel

theorem step_2006_3 : step 3 [] 3 98 6 8 2 [] = none := by
  decide +kernel

theorem step_2006_4 : step 4 [] 3 98 6 8 2 [] = none := by
  decide +kernel

theorem step_2006_5 : step 5 [] 3 98 6 8 2 [] = none := by
  decide +kernel

theorem shape_2006 : search 197 [] 3 98 6 8 2 9 [] =
    (((((search 196 [] 4 98 6 8 0 9 [] ++ search 196 [] 4 314 5 7 1 9 []) ++ search 196 [] 4 530 4 4 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2006]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2006_0, step_2006_1, step_2006_2, step_2006_3, step_2006_4, step_2006_5]

theorem empty_2006 : search 197 [] 3 98 6 8 2 9 [] = [] := by
  rw [shape_2006]
  rw [leaf_2007, leaf_2008, empty_2009]
  rfl
