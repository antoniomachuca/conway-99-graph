import Conway.Z11Kernel
import Conway.Z11Kernel.L1859
import Conway.Z11Kernel.L1860
import Conway.Z11Kernel.L1861

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1858 : rowOpen [57584] 7 116871 3 5 [0] = true := by
  decide +kernel

theorem step_1858_0 : step 0 [57584] 7 116871 3 5 5 [0] = some (8, 116871, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1858_1 : step 1 [57584] 7 116871 3 5 5 [0] = some (8, 396807, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1858_2 : step 2 [57584] 7 116871 3 5 5 [0] = some (8, 676743, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1858_3 : step 3 [57584] 7 116871 3 5 5 [0] = none := by
  decide +kernel

theorem step_1858_4 : step 4 [57584] 7 116871 3 5 5 [0] = none := by
  decide +kernel

theorem step_1858_5 : step 5 [57584] 7 116871 3 5 5 [0] = none := by
  decide +kernel

theorem shape_1858 : search 184 [57584] 7 116871 3 5 5 9 [0] =
    (((((search 183 [57584] 8 116871 3 5 5 9 [0] ++ search 183 [57584] 8 396807 2 4 5 9 [0]) ++ search 183 [57584] 8 676743 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1858]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1858_0, step_1858_1, step_1858_2, step_1858_3, step_1858_4, step_1858_5]

theorem empty_1858 : search 184 [57584] 7 116871 3 5 5 9 [0] = [] := by
  rw [shape_1858]
  rw [leaf_1859, leaf_1860, leaf_1861]
  rfl
