import Conway.Z11Kernel
import Conway.Z11Kernel.L1890
import Conway.Z11Kernel.L1891
import Conway.Z11Kernel.E1892

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1889 : rowOpen [57584] 8 584727 2 4 [0] = true := by
  decide +kernel

theorem step_1889_0 : step 0 [57584] 8 584727 2 4 5 [0] = some (9, 584727, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1889_1 : step 1 [57584] 8 584727 2 4 5 [0] = some (9, 2264343, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_1889_2 : step 2 [57584] 8 584727 2 4 5 [0] = some (9, 3943959, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1889_3 : step 3 [57584] 8 584727 2 4 5 [0] = none := by
  decide +kernel

theorem step_1889_4 : step 4 [57584] 8 584727 2 4 5 [0] = none := by
  decide +kernel

theorem step_1889_5 : step 5 [57584] 8 584727 2 4 5 [0] = none := by
  decide +kernel

theorem shape_1889 : search 183 [57584] 8 584727 2 4 5 9 [0] =
    (((((search 182 [57584] 9 584727 2 4 5 9 [0] ++ search 182 [57584] 9 2264343 1 3 5 9 [0]) ++ search 182 [57584] 9 3943959 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1889]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1889_0, step_1889_1, step_1889_2, step_1889_3, step_1889_4, step_1889_5]

theorem empty_1889 : search 183 [57584] 8 584727 2 4 5 9 [0] = [] := by
  rw [shape_1889]
  rw [leaf_1890, leaf_1891, empty_1892]
  rfl
