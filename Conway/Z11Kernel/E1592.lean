import Conway.Z11Kernel
import Conway.Z11Kernel.L1593
import Conway.Z11Kernel.L1594
import Conway.Z11Kernel.E1595
import Conway.Z11Kernel.L2002

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1592 : rowOpen [] 3 128 6 10 [] = true := by
  decide +kernel

theorem step_1592_0 : step 0 [] 3 128 6 10 3 [] = some (4, 128, 6, 10, 0, []) := by
  decide +kernel

theorem step_1592_1 : step 1 [] 3 128 6 10 3 [] = some (4, 344, 5, 9, 1, []) := by
  decide +kernel

theorem step_1592_2 : step 2 [] 3 128 6 10 3 [] = some (4, 560, 4, 6, 2, []) := by
  decide +kernel

theorem step_1592_3 : step 3 [] 3 128 6 10 3 [] = some (4, 776, 3, 1, 3, []) := by
  decide +kernel

theorem step_1592_4 : step 4 [] 3 128 6 10 3 [] = none := by
  decide +kernel

theorem step_1592_5 : step 5 [] 3 128 6 10 3 [] = none := by
  decide +kernel

theorem shape_1592 : search 197 [] 3 128 6 10 3 9 [] =
    (((((search 196 [] 4 128 6 10 0 9 [] ++ search 196 [] 4 344 5 9 1 9 []) ++ search 196 [] 4 560 4 6 2 9 []) ++ search 196 [] 4 776 3 1 3 9 []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1592]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1592_0, step_1592_1, step_1592_2, step_1592_3, step_1592_4, step_1592_5]

theorem empty_1592 : search 197 [] 3 128 6 10 3 9 [] = [] := by
  rw [shape_1592]
  rw [leaf_1593, leaf_1594, empty_1595, leaf_2002]
  rfl
