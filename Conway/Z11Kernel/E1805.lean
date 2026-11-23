import Conway.Z11Kernel
import Conway.Z11Kernel.L1806
import Conway.Z11Kernel.L1807
import Conway.Z11Kernel.E1808
import Conway.Z11Kernel.E1816
import Conway.Z11Kernel.L1823

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1805 : rowOpen [57584] 5 1311 8 18 [5] = true := by
  decide +kernel

theorem step_1805_0 : step 0 [57584] 5 1311 8 18 5 [5] = some (6, 1311, 8, 18, 5, [5]) := by
  decide +kernel

theorem step_1805_1 : step 1 [57584] 5 1311 8 18 5 [5] = some (6, 9087, 7, 17, 5, [4]) := by
  decide +kernel

theorem step_1805_2 : step 2 [57584] 5 1311 8 18 5 [5] = some (6, 16863, 6, 14, 5, [3]) := by
  decide +kernel

theorem step_1805_3 : step 3 [57584] 5 1311 8 18 5 [5] = some (6, 24639, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_1805_4 : step 4 [57584] 5 1311 8 18 5 [5] = some (6, 32415, 4, 2, 5, [1]) := by
  decide +kernel

theorem step_1805_5 : step 5 [57584] 5 1311 8 18 5 [5] = none := by
  decide +kernel

theorem shape_1805 : search 186 [57584] 5 1311 8 18 5 9 [5] =
    (((((search 185 [57584] 6 1311 8 18 5 9 [5] ++ search 185 [57584] 6 9087 7 17 5 9 [4]) ++ search 185 [57584] 6 16863 6 14 5 9 [3]) ++ search 185 [57584] 6 24639 5 9 5 9 [2]) ++ search 185 [57584] 6 32415 4 2 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1805]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1805_0, step_1805_1, step_1805_2, step_1805_3, step_1805_4, step_1805_5]

theorem empty_1805 : search 186 [57584] 5 1311 8 18 5 9 [5] = [] := by
  rw [shape_1805]
  rw [leaf_1806, leaf_1807, empty_1808, empty_1816, leaf_1823]
  rfl
