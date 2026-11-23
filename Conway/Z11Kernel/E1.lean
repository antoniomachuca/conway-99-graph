import Conway.Z11Kernel
import Conway.Z11Kernel.L2
import Conway.Z11Kernel.L3
import Conway.Z11Kernel.L4
import Conway.Z11Kernel.E5
import Conway.Z11Kernel.E978
import Conway.Z11Kernel.L1583

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1 : rowOpen [] 1 0 14 34 [] = true := by
  decide +kernel

theorem step_1_0 : step 0 [] 1 0 14 34 5 [] = some (2, 0, 14, 34, 0, []) := by
  decide +kernel

theorem step_1_1 : step 1 [] 1 0 14 34 5 [] = some (2, 6, 13, 33, 1, []) := by
  decide +kernel

theorem step_1_2 : step 2 [] 1 0 14 34 5 [] = some (2, 12, 12, 30, 2, []) := by
  decide +kernel

theorem step_1_3 : step 3 [] 1 0 14 34 5 [] = some (2, 18, 11, 25, 3, []) := by
  decide +kernel

theorem step_1_4 : step 4 [] 1 0 14 34 5 [] = some (2, 24, 10, 18, 4, []) := by
  decide +kernel

theorem step_1_5 : step 5 [] 1 0 14 34 5 [] = some (2, 30, 9, 9, 5, []) := by
  decide +kernel

theorem shape_1 : search 199 [] 1 0 14 34 5 9 [] =
    (((((search 198 [] 2 0 14 34 0 9 [] ++ search 198 [] 2 6 13 33 1 9 []) ++ search 198 [] 2 12 12 30 2 9 []) ++ search 198 [] 2 18 11 25 3 9 []) ++ search 198 [] 2 24 10 18 4 9 []) ++ search 198 [] 2 30 9 9 5 9 []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1_0, step_1_1, step_1_2, step_1_3, step_1_4, step_1_5]

theorem empty_1 : search 199 [] 1 0 14 34 5 9 [] = [] := by
  rw [shape_1]
  rw [leaf_2, leaf_3, leaf_4, empty_5, empty_978, leaf_1583]
  rfl
