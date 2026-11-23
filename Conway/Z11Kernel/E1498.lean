import Conway.Z11Kernel
import Conway.Z11Kernel.L1499
import Conway.Z11Kernel.E1500

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1498 : rowOpen [] 8 336228 1 1 [] = true := by
  decide +kernel

theorem step_1498_0 : step 0 [] 8 336228 1 1 1 [] = some (9, 336228, 1, 1, 0, []) := by
  decide +kernel

theorem step_1498_1 : step 1 [] 8 336228 1 1 1 [] = some (9, 2015844, 0, 0, 1, []) := by
  decide +kernel

theorem step_1498_2 : step 2 [] 8 336228 1 1 1 [] = none := by
  decide +kernel

theorem step_1498_3 : step 3 [] 8 336228 1 1 1 [] = none := by
  decide +kernel

theorem step_1498_4 : step 4 [] 8 336228 1 1 1 [] = none := by
  decide +kernel

theorem step_1498_5 : step 5 [] 8 336228 1 1 1 [] = none := by
  decide +kernel

theorem shape_1498 : search 192 [] 8 336228 1 1 1 9 [] =
    (((((search 191 [] 9 336228 1 1 0 9 [] ++ search 191 [] 9 2015844 0 0 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1498]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1498_0, step_1498_1, step_1498_2, step_1498_3, step_1498_4, step_1498_5]

theorem empty_1498 : search 192 [] 8 336228 1 1 1 9 [] = [] := by
  rw [shape_1498]
  rw [leaf_1499, empty_1500]
  rfl
