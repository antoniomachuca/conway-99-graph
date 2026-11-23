import Conway.Z11Kernel
import Conway.Z11Kernel.L1827
import Conway.Z11Kernel.L1828
import Conway.Z11Kernel.E1829

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1826 : rowOpen [57584] 6 10383 6 14 [2] = true := by
  decide +kernel

theorem step_1826_0 : step 0 [57584] 6 10383 6 14 5 [2] = some (7, 10383, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1826_1 : step 1 [57584] 6 10383 6 14 5 [2] = some (7, 57039, 5, 13, 5, [1]) := by
  decide +kernel

theorem step_1826_2 : step 2 [57584] 6 10383 6 14 5 [2] = some (7, 103695, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1826_3 : step 3 [57584] 6 10383 6 14 5 [2] = none := by
  decide +kernel

theorem step_1826_4 : step 4 [57584] 6 10383 6 14 5 [2] = none := by
  decide +kernel

theorem step_1826_5 : step 5 [57584] 6 10383 6 14 5 [2] = none := by
  decide +kernel

theorem shape_1826 : search 185 [57584] 6 10383 6 14 5 9 [2] =
    (((((search 184 [57584] 7 10383 6 14 5 9 [2] ++ search 184 [57584] 7 57039 5 13 5 9 [1]) ++ search 184 [57584] 7 103695 4 10 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1826]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1826_0, step_1826_1, step_1826_2, step_1826_3, step_1826_4, step_1826_5]

theorem empty_1826 : search 185 [57584] 6 10383 6 14 5 9 [2] = [] := by
  rw [shape_1826]
  rw [leaf_1827, leaf_1828, empty_1829]
  rfl
