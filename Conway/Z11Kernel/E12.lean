import Conway.Z11Kernel
import Conway.Z11Kernel.L13
import Conway.Z11Kernel.L14
import Conway.Z11Kernel.E15

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_12 : rowOpen [] 4 558 6 12 [] = true := by
  decide +kernel

theorem step_12_0 : step 0 [] 4 558 6 12 2 [] = some (5, 558, 6, 12, 0, []) := by
  decide +kernel

theorem step_12_1 : step 1 [] 4 558 6 12 2 [] = some (5, 1854, 5, 11, 1, []) := by
  decide +kernel

theorem step_12_2 : step 2 [] 4 558 6 12 2 [] = some (5, 3150, 4, 8, 2, []) := by
  decide +kernel

theorem step_12_3 : step 3 [] 4 558 6 12 2 [] = none := by
  decide +kernel

theorem step_12_4 : step 4 [] 4 558 6 12 2 [] = none := by
  decide +kernel

theorem step_12_5 : step 5 [] 4 558 6 12 2 [] = none := by
  decide +kernel

theorem shape_12 : search 196 [] 4 558 6 12 2 9 [] =
    (((((search 195 [] 5 558 6 12 0 9 [] ++ search 195 [] 5 1854 5 11 1 9 []) ++ search 195 [] 5 3150 4 8 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_12]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_12_0, step_12_1, step_12_2, step_12_3, step_12_4, step_12_5]

theorem empty_12 : search 196 [] 4 558 6 12 2 9 [] = [] := by
  rw [shape_12]
  rw [leaf_13, leaf_14, empty_15]
  rfl
