import Conway.Z11Kernel
import Conway.Z11Kernel.L1817
import Conway.Z11Kernel.L1818
import Conway.Z11Kernel.E1819

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1816 : rowOpen [57584] 6 24639 5 9 [2] = true := by
  decide +kernel

theorem step_1816_0 : step 0 [57584] 6 24639 5 9 5 [2] = some (7, 24639, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_1816_1 : step 1 [57584] 6 24639 5 9 5 [2] = some (7, 71295, 4, 8, 5, [1]) := by
  decide +kernel

theorem step_1816_2 : step 2 [57584] 6 24639 5 9 5 [2] = some (7, 117951, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1816_3 : step 3 [57584] 6 24639 5 9 5 [2] = none := by
  decide +kernel

theorem step_1816_4 : step 4 [57584] 6 24639 5 9 5 [2] = none := by
  decide +kernel

theorem step_1816_5 : step 5 [57584] 6 24639 5 9 5 [2] = none := by
  decide +kernel

theorem shape_1816 : search 185 [57584] 6 24639 5 9 5 9 [2] =
    (((((search 184 [57584] 7 24639 5 9 5 9 [2] ++ search 184 [57584] 7 71295 4 8 5 9 [1]) ++ search 184 [57584] 7 117951 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1816]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1816_0, step_1816_1, step_1816_2, step_1816_3, step_1816_4, step_1816_5]

theorem empty_1816 : search 185 [57584] 6 24639 5 9 5 9 [2] = [] := by
  rw [shape_1816]
  rw [leaf_1817, leaf_1818, empty_1819]
  rfl
