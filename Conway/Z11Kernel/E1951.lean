import Conway.Z11Kernel
import Conway.Z11Kernel.L1952
import Conway.Z11Kernel.L1953
import Conway.Z11Kernel.E1954
import Conway.Z11Kernel.L1962
import Conway.Z11Kernel.L1963

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1951 : rowOpen [57584] 5 51 8 18 [4] = true := by
  decide +kernel

theorem step_1951_0 : step 0 [57584] 5 51 8 18 5 [4] = some (6, 51, 8, 18, 5, [4]) := by
  decide +kernel

theorem step_1951_1 : step 1 [57584] 5 51 8 18 5 [4] = some (6, 7827, 7, 17, 5, [3]) := by
  decide +kernel

theorem step_1951_2 : step 2 [57584] 5 51 8 18 5 [4] = some (6, 15603, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1951_3 : step 3 [57584] 5 51 8 18 5 [4] = some (6, 23379, 5, 9, 5, [1]) := by
  decide +kernel

theorem step_1951_4 : step 4 [57584] 5 51 8 18 5 [4] = some (6, 31155, 4, 2, 5, [0]) := by
  decide +kernel

theorem step_1951_5 : step 5 [57584] 5 51 8 18 5 [4] = none := by
  decide +kernel

theorem shape_1951 : search 186 [57584] 5 51 8 18 5 9 [4] =
    (((((search 185 [57584] 6 51 8 18 5 9 [4] ++ search 185 [57584] 6 7827 7 17 5 9 [3]) ++ search 185 [57584] 6 15603 6 14 5 9 [2]) ++ search 185 [57584] 6 23379 5 9 5 9 [1]) ++ search 185 [57584] 6 31155 4 2 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1951]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1951_0, step_1951_1, step_1951_2, step_1951_3, step_1951_4, step_1951_5]

theorem empty_1951 : search 186 [57584] 5 51 8 18 5 9 [4] = [] := by
  rw [shape_1951]
  rw [leaf_1952, leaf_1953, empty_1954, leaf_1962, leaf_1963]
  rfl
