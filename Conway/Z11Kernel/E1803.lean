import Conway.Z11Kernel
import Conway.Z11Kernel.L1804
import Conway.Z11Kernel.E1805
import Conway.Z11Kernel.E1824
import Conway.Z11Kernel.L1842

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1803 : rowOpen [57584] 4 15 9 19 [7] = true := by
  decide +kernel

theorem step_1803_0 : step 0 [57584] 4 15 9 19 5 [7] = some (5, 15, 9, 19, 5, [7]) := by
  decide +kernel

theorem step_1803_1 : step 1 [57584] 4 15 9 19 5 [7] = some (5, 1311, 8, 18, 5, [5]) := by
  decide +kernel

theorem step_1803_2 : step 2 [57584] 4 15 9 19 5 [7] = some (5, 2607, 7, 15, 5, [3]) := by
  decide +kernel

theorem step_1803_3 : step 3 [57584] 4 15 9 19 5 [7] = some (5, 3903, 6, 10, 5, [1]) := by
  decide +kernel

theorem step_1803_4 : step 4 [57584] 4 15 9 19 5 [7] = none := by
  decide +kernel

theorem step_1803_5 : step 5 [57584] 4 15 9 19 5 [7] = none := by
  decide +kernel

theorem shape_1803 : search 187 [57584] 4 15 9 19 5 9 [7] =
    (((((search 186 [57584] 5 15 9 19 5 9 [7] ++ search 186 [57584] 5 1311 8 18 5 9 [5]) ++ search 186 [57584] 5 2607 7 15 5 9 [3]) ++ search 186 [57584] 5 3903 6 10 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1803]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1803_0, step_1803_1, step_1803_2, step_1803_3, step_1803_4, step_1803_5]

theorem empty_1803 : search 187 [57584] 4 15 9 19 5 9 [7] = [] := by
  rw [shape_1803]
  rw [leaf_1804, empty_1805, empty_1824, leaf_1842]
  rfl
