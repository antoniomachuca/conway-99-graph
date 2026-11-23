import Conway.Z11Kernel
import Conway.Z11Kernel.L1837
import Conway.Z11Kernel.L1838
import Conway.Z11Kernel.L1839
import Conway.Z11Kernel.L1840

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1836 : rowOpen [57584] 7 64815 4 10 [0] = true := by
  decide +kernel

theorem step_1836_0 : step 0 [57584] 7 64815 4 10 5 [0] = some (8, 64815, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1836_1 : step 1 [57584] 7 64815 4 10 5 [0] = some (8, 344751, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1836_2 : step 2 [57584] 7 64815 4 10 5 [0] = some (8, 624687, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1836_3 : step 3 [57584] 7 64815 4 10 5 [0] = some (8, 904623, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1836_4 : step 4 [57584] 7 64815 4 10 5 [0] = none := by
  decide +kernel

theorem step_1836_5 : step 5 [57584] 7 64815 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1836 : search 184 [57584] 7 64815 4 10 5 9 [0] =
    (((((search 183 [57584] 8 64815 4 10 5 9 [0] ++ search 183 [57584] 8 344751 3 9 5 9 [0]) ++ search 183 [57584] 8 624687 2 6 5 9 [0]) ++ search 183 [57584] 8 904623 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1836]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1836_0, step_1836_1, step_1836_2, step_1836_3, step_1836_4, step_1836_5]

theorem empty_1836 : search 184 [57584] 7 64815 4 10 5 9 [0] = [] := by
  rw [shape_1836]
  rw [leaf_1837, leaf_1838, leaf_1839, leaf_1840]
  rfl
