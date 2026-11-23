import Conway.Z11Kernel
import Conway.Z11Kernel.L2377
import Conway.Z11Kernel.L2378
import Conway.Z11Kernel.E2379

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2376 : rowOpen [] 2 16 8 10 [] = true := by
  decide +kernel

theorem step_2376_0 : step 0 [] 2 16 8 10 2 [] = some (3, 16, 8, 10, 0, []) := by
  decide +kernel

theorem step_2376_1 : step 1 [] 2 16 8 10 2 [] = some (3, 52, 7, 9, 1, []) := by
  decide +kernel

theorem step_2376_2 : step 2 [] 2 16 8 10 2 [] = some (3, 88, 6, 6, 2, []) := by
  decide +kernel

theorem step_2376_3 : step 3 [] 2 16 8 10 2 [] = none := by
  decide +kernel

theorem step_2376_4 : step 4 [] 2 16 8 10 2 [] = none := by
  decide +kernel

theorem step_2376_5 : step 5 [] 2 16 8 10 2 [] = none := by
  decide +kernel

theorem shape_2376 : search 198 [] 2 16 8 10 2 9 [] =
    (((((search 197 [] 3 16 8 10 0 9 [] ++ search 197 [] 3 52 7 9 1 9 []) ++ search 197 [] 3 88 6 6 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2376]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2376_0, step_2376_1, step_2376_2, step_2376_3, step_2376_4, step_2376_5]

theorem empty_2376 : search 198 [] 2 16 8 10 2 9 [] = [] := by
  rw [shape_2376]
  rw [leaf_2377, leaf_2378, empty_2379]
  rfl
