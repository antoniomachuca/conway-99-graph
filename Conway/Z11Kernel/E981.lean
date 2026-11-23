import Conway.Z11Kernel
import Conway.Z11Kernel.L982
import Conway.Z11Kernel.L983
import Conway.Z11Kernel.E984

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_981 : rowOpen [] 3 96 8 14 [] = true := by
  decide +kernel

theorem step_981_0 : step 0 [] 3 96 8 14 2 [] = some (4, 96, 8, 14, 0, []) := by
  decide +kernel

theorem step_981_1 : step 1 [] 3 96 8 14 2 [] = some (4, 312, 7, 13, 1, []) := by
  decide +kernel

theorem step_981_2 : step 2 [] 3 96 8 14 2 [] = some (4, 528, 6, 10, 2, []) := by
  decide +kernel

theorem step_981_3 : step 3 [] 3 96 8 14 2 [] = none := by
  decide +kernel

theorem step_981_4 : step 4 [] 3 96 8 14 2 [] = none := by
  decide +kernel

theorem step_981_5 : step 5 [] 3 96 8 14 2 [] = none := by
  decide +kernel

theorem shape_981 : search 197 [] 3 96 8 14 2 9 [] =
    (((((search 196 [] 4 96 8 14 0 9 [] ++ search 196 [] 4 312 7 13 1 9 []) ++ search 196 [] 4 528 6 10 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_981]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_981_0, step_981_1, step_981_2, step_981_3, step_981_4, step_981_5]

theorem empty_981 : search 197 [] 3 96 8 14 2 9 [] = [] := by
  rw [shape_981]
  rw [leaf_982, leaf_983, empty_984]
  rfl
