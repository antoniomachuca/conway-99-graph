import Conway.Z11Kernel
import Conway.Z11Kernel.L1585
import Conway.Z11Kernel.L1586
import Conway.Z11Kernel.L1587
import Conway.Z11Kernel.E1588
import Conway.Z11Kernel.E2003
import Conway.Z11Kernel.L2372

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1584 : rowOpen [] 1 2 12 28 [] = true := by
  decide +kernel

theorem step_1584_0 : step 0 [] 1 2 12 28 5 [] = some (2, 2, 12, 28, 0, []) := by
  decide +kernel

theorem step_1584_1 : step 1 [] 1 2 12 28 5 [] = some (2, 8, 11, 27, 1, []) := by
  decide +kernel

theorem step_1584_2 : step 2 [] 1 2 12 28 5 [] = some (2, 14, 10, 24, 2, []) := by
  decide +kernel

theorem step_1584_3 : step 3 [] 1 2 12 28 5 [] = some (2, 20, 9, 19, 3, []) := by
  decide +kernel

theorem step_1584_4 : step 4 [] 1 2 12 28 5 [] = some (2, 26, 8, 12, 4, []) := by
  decide +kernel

theorem step_1584_5 : step 5 [] 1 2 12 28 5 [] = some (2, 32, 7, 3, 5, []) := by
  decide +kernel

theorem shape_1584 : search 199 [] 1 2 12 28 5 9 [] =
    (((((search 198 [] 2 2 12 28 0 9 [] ++ search 198 [] 2 8 11 27 1 9 []) ++ search 198 [] 2 14 10 24 2 9 []) ++ search 198 [] 2 20 9 19 3 9 []) ++ search 198 [] 2 26 8 12 4 9 []) ++ search 198 [] 2 32 7 3 5 9 []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1584]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1584_0, step_1584_1, step_1584_2, step_1584_3, step_1584_4, step_1584_5]

theorem empty_1584 : search 199 [] 1 2 12 28 5 9 [] = [] := by
  rw [shape_1584]
  rw [leaf_1585, leaf_1586, leaf_1587, empty_1588, empty_2003, leaf_2372]
  rfl
