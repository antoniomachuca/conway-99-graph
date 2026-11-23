import Conway.Z11Kernel
import Conway.Z11Kernel.L1825
import Conway.Z11Kernel.E1826
import Conway.Z11Kernel.E1834
import Conway.Z11Kernel.L1841

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1824 : rowOpen [57584] 5 2607 7 15 [3] = true := by
  decide +kernel

theorem step_1824_0 : step 0 [57584] 5 2607 7 15 5 [3] = some (6, 2607, 7, 15, 5, [3]) := by
  decide +kernel

theorem step_1824_1 : step 1 [57584] 5 2607 7 15 5 [3] = some (6, 10383, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1824_2 : step 2 [57584] 5 2607 7 15 5 [3] = some (6, 18159, 5, 11, 5, [1]) := by
  decide +kernel

theorem step_1824_3 : step 3 [57584] 5 2607 7 15 5 [3] = some (6, 25935, 4, 6, 5, [0]) := by
  decide +kernel

theorem step_1824_4 : step 4 [57584] 5 2607 7 15 5 [3] = none := by
  decide +kernel

theorem step_1824_5 : step 5 [57584] 5 2607 7 15 5 [3] = none := by
  decide +kernel

theorem shape_1824 : search 186 [57584] 5 2607 7 15 5 9 [3] =
    (((((search 185 [57584] 6 2607 7 15 5 9 [3] ++ search 185 [57584] 6 10383 6 14 5 9 [2]) ++ search 185 [57584] 6 18159 5 11 5 9 [1]) ++ search 185 [57584] 6 25935 4 6 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1824]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1824_0, step_1824_1, step_1824_2, step_1824_3, step_1824_4, step_1824_5]

theorem empty_1824 : search 186 [57584] 5 2607 7 15 5 9 [3] = [] := by
  rw [shape_1824]
  rw [leaf_1825, empty_1826, empty_1834, leaf_1841]
  rfl
