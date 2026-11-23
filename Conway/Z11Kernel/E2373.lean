import Conway.Z11Kernel
import Conway.Z11Kernel.L2374
import Conway.Z11Kernel.L2375
import Conway.Z11Kernel.E2376
import Conway.Z11Kernel.L8808

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2373 : rowOpen [] 1 4 10 14 [] = true := by
  decide +kernel

theorem step_2373_0 : step 0 [] 1 4 10 14 5 [] = some (2, 4, 10, 14, 0, []) := by
  decide +kernel

theorem step_2373_1 : step 1 [] 1 4 10 14 5 [] = some (2, 10, 9, 13, 1, []) := by
  decide +kernel

theorem step_2373_2 : step 2 [] 1 4 10 14 5 [] = some (2, 16, 8, 10, 2, []) := by
  decide +kernel

theorem step_2373_3 : step 3 [] 1 4 10 14 5 [] = some (2, 22, 7, 5, 3, []) := by
  decide +kernel

theorem step_2373_4 : step 4 [] 1 4 10 14 5 [] = none := by
  decide +kernel

theorem step_2373_5 : step 5 [] 1 4 10 14 5 [] = none := by
  decide +kernel

theorem shape_2373 : search 199 [] 1 4 10 14 5 9 [] =
    (((((search 198 [] 2 4 10 14 0 9 [] ++ search 198 [] 2 10 9 13 1 9 []) ++ search 198 [] 2 16 8 10 2 9 []) ++ search 198 [] 2 22 7 5 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2373]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2373_0, step_2373_1, step_2373_2, step_2373_3, step_2373_4, step_2373_5]

theorem empty_2373 : search 199 [] 1 4 10 14 5 9 [] = [] := by
  rw [shape_2373]
  rw [leaf_2374, leaf_2375, empty_2376, leaf_8808]
  rfl
