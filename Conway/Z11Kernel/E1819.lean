import Conway.Z11Kernel
import Conway.Z11Kernel.L1820
import Conway.Z11Kernel.L1821
import Conway.Z11Kernel.L1822

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1819 : rowOpen [57584] 7 117951 3 5 [0] = true := by
  decide +kernel

theorem step_1819_0 : step 0 [57584] 7 117951 3 5 5 [0] = some (8, 117951, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1819_1 : step 1 [57584] 7 117951 3 5 5 [0] = some (8, 397887, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1819_2 : step 2 [57584] 7 117951 3 5 5 [0] = some (8, 677823, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1819_3 : step 3 [57584] 7 117951 3 5 5 [0] = none := by
  decide +kernel

theorem step_1819_4 : step 4 [57584] 7 117951 3 5 5 [0] = none := by
  decide +kernel

theorem step_1819_5 : step 5 [57584] 7 117951 3 5 5 [0] = none := by
  decide +kernel

theorem shape_1819 : search 184 [57584] 7 117951 3 5 5 9 [0] =
    (((((search 183 [57584] 8 117951 3 5 5 9 [0] ++ search 183 [57584] 8 397887 2 4 5 9 [0]) ++ search 183 [57584] 8 677823 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1819]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1819_0, step_1819_1, step_1819_2, step_1819_3, step_1819_4, step_1819_5]

theorem empty_1819 : search 184 [57584] 7 117951 3 5 5 9 [0] = [] := by
  rw [shape_1819]
  rw [leaf_1820, leaf_1821, leaf_1822]
  rfl
