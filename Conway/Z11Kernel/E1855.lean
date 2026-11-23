import Conway.Z11Kernel
import Conway.Z11Kernel.L1856
import Conway.Z11Kernel.L1857
import Conway.Z11Kernel.E1858

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1855 : rowOpen [57584] 6 23559 5 9 [2] = true := by
  decide +kernel

theorem step_1855_0 : step 0 [57584] 6 23559 5 9 5 [2] = some (7, 23559, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_1855_1 : step 1 [57584] 6 23559 5 9 5 [2] = some (7, 70215, 4, 8, 5, [1]) := by
  decide +kernel

theorem step_1855_2 : step 2 [57584] 6 23559 5 9 5 [2] = some (7, 116871, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1855_3 : step 3 [57584] 6 23559 5 9 5 [2] = none := by
  decide +kernel

theorem step_1855_4 : step 4 [57584] 6 23559 5 9 5 [2] = none := by
  decide +kernel

theorem step_1855_5 : step 5 [57584] 6 23559 5 9 5 [2] = none := by
  decide +kernel

theorem shape_1855 : search 185 [57584] 6 23559 5 9 5 9 [2] =
    (((((search 184 [57584] 7 23559 5 9 5 9 [2] ++ search 184 [57584] 7 70215 4 8 5 9 [1]) ++ search 184 [57584] 7 116871 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1855]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1855_0, step_1855_1, step_1855_2, step_1855_3, step_1855_4, step_1855_5]

theorem empty_1855 : search 185 [57584] 6 23559 5 9 5 9 [2] = [] := by
  rw [shape_1855]
  rw [leaf_1856, leaf_1857, empty_1858]
  rfl
