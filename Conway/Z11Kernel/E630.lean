import Conway.Z11Kernel
import Conway.Z11Kernel.L631
import Conway.Z11Kernel.E632

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_630 : rowOpen [] 5 3366 3 3 [] = true := by
  decide +kernel

theorem step_630_0 : step 0 [] 5 3366 3 3 2 [] = some (6, 3366, 3, 3, 0, []) := by
  decide +kernel

theorem step_630_1 : step 1 [] 5 3366 3 3 2 [] = some (6, 11142, 2, 2, 1, []) := by
  decide +kernel

theorem step_630_2 : step 2 [] 5 3366 3 3 2 [] = none := by
  decide +kernel

theorem step_630_3 : step 3 [] 5 3366 3 3 2 [] = none := by
  decide +kernel

theorem step_630_4 : step 4 [] 5 3366 3 3 2 [] = none := by
  decide +kernel

theorem step_630_5 : step 5 [] 5 3366 3 3 2 [] = none := by
  decide +kernel

theorem shape_630 : search 195 [] 5 3366 3 3 2 9 [] =
    (((((search 194 [] 6 3366 3 3 0 9 [] ++ search 194 [] 6 11142 2 2 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_630]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_630_0, step_630_1, step_630_2, step_630_3, step_630_4, step_630_5]

theorem empty_630 : search 195 [] 5 3366 3 3 2 9 [] = [] := by
  rw [shape_630]
  rw [leaf_631, empty_632]
  rfl
