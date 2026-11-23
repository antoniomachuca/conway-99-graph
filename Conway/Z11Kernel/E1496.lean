import Conway.Z11Kernel
import Conway.Z11Kernel.L1497
import Conway.Z11Kernel.E1498

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1496 : rowOpen [] 7 56292 2 2 [] = true := by
  decide +kernel

theorem step_1496_0 : step 0 [] 7 56292 2 2 1 [] = some (8, 56292, 2, 2, 0, []) := by
  decide +kernel

theorem step_1496_1 : step 1 [] 7 56292 2 2 1 [] = some (8, 336228, 1, 1, 1, []) := by
  decide +kernel

theorem step_1496_2 : step 2 [] 7 56292 2 2 1 [] = none := by
  decide +kernel

theorem step_1496_3 : step 3 [] 7 56292 2 2 1 [] = none := by
  decide +kernel

theorem step_1496_4 : step 4 [] 7 56292 2 2 1 [] = none := by
  decide +kernel

theorem step_1496_5 : step 5 [] 7 56292 2 2 1 [] = none := by
  decide +kernel

theorem shape_1496 : search 193 [] 7 56292 2 2 1 9 [] =
    (((((search 192 [] 8 56292 2 2 0 9 [] ++ search 192 [] 8 336228 1 1 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1496]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1496_0, step_1496_1, step_1496_2, step_1496_3, step_1496_4, step_1496_5]

theorem empty_1496 : search 193 [] 7 56292 2 2 1 9 [] = [] := by
  rw [shape_1496]
  rw [leaf_1497, empty_1498]
  rfl
