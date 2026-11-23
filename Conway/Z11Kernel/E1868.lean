import Conway.Z11Kernel
import Conway.Z11Kernel.L1869
import Conway.Z11Kernel.L1870
import Conway.Z11Kernel.E1871

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1868 : rowOpen [57584] 7 141495 4 8 [0] = true := by
  decide +kernel

theorem step_1868_0 : step 0 [57584] 7 141495 4 8 5 [0] = some (8, 141495, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_1868_1 : step 1 [57584] 7 141495 4 8 5 [0] = some (8, 421431, 3, 7, 5, [0]) := by
  decide +kernel

theorem step_1868_2 : step 2 [57584] 7 141495 4 8 5 [0] = some (8, 701367, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1868_3 : step 3 [57584] 7 141495 4 8 5 [0] = none := by
  decide +kernel

theorem step_1868_4 : step 4 [57584] 7 141495 4 8 5 [0] = none := by
  decide +kernel

theorem step_1868_5 : step 5 [57584] 7 141495 4 8 5 [0] = none := by
  decide +kernel

theorem shape_1868 : search 184 [57584] 7 141495 4 8 5 9 [0] =
    (((((search 183 [57584] 8 141495 4 8 5 9 [0] ++ search 183 [57584] 8 421431 3 7 5 9 [0]) ++ search 183 [57584] 8 701367 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1868]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1868_0, step_1868_1, step_1868_2, step_1868_3, step_1868_4, step_1868_5]

theorem empty_1868 : search 184 [57584] 7 141495 4 8 5 9 [0] = [] := by
  rw [shape_1868]
  rw [leaf_1869, leaf_1870, empty_1871]
  rfl
