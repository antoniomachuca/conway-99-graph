import Conway.Z11Kernel
import Conway.Z11Kernel.L1813
import Conway.Z11Kernel.L1814
import Conway.Z11Kernel.L1815

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1812 : rowOpen [57584] 7 156831 3 5 [0] = true := by
  decide +kernel

theorem step_1812_0 : step 0 [57584] 7 156831 3 5 5 [0] = some (8, 156831, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1812_1 : step 1 [57584] 7 156831 3 5 5 [0] = some (8, 436767, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1812_2 : step 2 [57584] 7 156831 3 5 5 [0] = some (8, 716703, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1812_3 : step 3 [57584] 7 156831 3 5 5 [0] = none := by
  decide +kernel

theorem step_1812_4 : step 4 [57584] 7 156831 3 5 5 [0] = none := by
  decide +kernel

theorem step_1812_5 : step 5 [57584] 7 156831 3 5 5 [0] = none := by
  decide +kernel

theorem shape_1812 : search 184 [57584] 7 156831 3 5 5 9 [0] =
    (((((search 183 [57584] 8 156831 3 5 5 9 [0] ++ search 183 [57584] 8 436767 2 4 5 9 [0]) ++ search 183 [57584] 8 716703 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1812]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1812_0, step_1812_1, step_1812_2, step_1812_3, step_1812_4, step_1812_5]

theorem empty_1812 : search 184 [57584] 7 156831 3 5 5 9 [0] = [] := by
  rw [shape_1812]
  rw [leaf_1813, leaf_1814, leaf_1815]
  rfl
