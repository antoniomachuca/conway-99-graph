import Conway.Z11Kernel
import Conway.Z11Kernel.L2380
import Conway.Z11Kernel.E2381
import Conway.Z11Kernel.L8807

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2379 : rowOpen [] 3 88 6 6 [] = true := by
  decide +kernel

theorem step_2379_0 : step 0 [] 3 88 6 6 2 [] = some (4, 88, 6, 6, 0, []) := by
  decide +kernel

theorem step_2379_1 : step 1 [] 3 88 6 6 2 [] = some (4, 304, 5, 5, 1, []) := by
  decide +kernel

theorem step_2379_2 : step 2 [] 3 88 6 6 2 [] = some (4, 520, 4, 2, 2, []) := by
  decide +kernel

theorem step_2379_3 : step 3 [] 3 88 6 6 2 [] = none := by
  decide +kernel

theorem step_2379_4 : step 4 [] 3 88 6 6 2 [] = none := by
  decide +kernel

theorem step_2379_5 : step 5 [] 3 88 6 6 2 [] = none := by
  decide +kernel

theorem shape_2379 : search 197 [] 3 88 6 6 2 9 [] =
    (((((search 196 [] 4 88 6 6 0 9 [] ++ search 196 [] 4 304 5 5 1 9 []) ++ search 196 [] 4 520 4 2 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2379]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2379_0, step_2379_1, step_2379_2, step_2379_3, step_2379_4, step_2379_5]

theorem empty_2379 : search 197 [] 3 88 6 6 2 9 [] = [] := by
  rw [shape_2379]
  rw [leaf_2380, empty_2381, leaf_8807]
  rfl
