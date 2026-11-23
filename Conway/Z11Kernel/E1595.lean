import Conway.Z11Kernel
import Conway.Z11Kernel.L1596
import Conway.Z11Kernel.L1597
import Conway.Z11Kernel.E1598

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1595 : rowOpen [] 4 560 4 6 [] = true := by
  decide +kernel

theorem step_1595_0 : step 0 [] 4 560 4 6 2 [] = some (5, 560, 4, 6, 0, []) := by
  decide +kernel

theorem step_1595_1 : step 1 [] 4 560 4 6 2 [] = some (5, 1856, 3, 5, 1, []) := by
  decide +kernel

theorem step_1595_2 : step 2 [] 4 560 4 6 2 [] = some (5, 3152, 2, 2, 2, []) := by
  decide +kernel

theorem step_1595_3 : step 3 [] 4 560 4 6 2 [] = none := by
  decide +kernel

theorem step_1595_4 : step 4 [] 4 560 4 6 2 [] = none := by
  decide +kernel

theorem step_1595_5 : step 5 [] 4 560 4 6 2 [] = none := by
  decide +kernel

theorem shape_1595 : search 196 [] 4 560 4 6 2 9 [] =
    (((((search 195 [] 5 560 4 6 0 9 [] ++ search 195 [] 5 1856 3 5 1 9 []) ++ search 195 [] 5 3152 2 2 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1595]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1595_0, step_1595_1, step_1595_2, step_1595_3, step_1595_4, step_1595_5]

theorem empty_1595 : search 196 [] 4 560 4 6 2 9 [] = [] := by
  rw [shape_1595]
  rw [leaf_1596, leaf_1597, empty_1598]
  rfl
