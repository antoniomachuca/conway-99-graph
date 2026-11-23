import Conway.Z11Kernel
import Conway.Z11Kernel.L1927
import Conway.Z11Kernel.E1928

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1926 : rowOpen [57584] 6 15999 5 11 [1] = true := by
  decide +kernel

theorem step_1926_0 : step 0 [57584] 6 15999 5 11 5 [1] = some (7, 15999, 5, 11, 5, [1]) := by
  decide +kernel

theorem step_1926_1 : step 1 [57584] 6 15999 5 11 5 [1] = some (7, 62655, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1926_2 : step 2 [57584] 6 15999 5 11 5 [1] = none := by
  decide +kernel

theorem step_1926_3 : step 3 [57584] 6 15999 5 11 5 [1] = none := by
  decide +kernel

theorem step_1926_4 : step 4 [57584] 6 15999 5 11 5 [1] = none := by
  decide +kernel

theorem step_1926_5 : step 5 [57584] 6 15999 5 11 5 [1] = none := by
  decide +kernel

theorem shape_1926 : search 185 [57584] 6 15999 5 11 5 9 [1] =
    (((((search 184 [57584] 7 15999 5 11 5 9 [1] ++ search 184 [57584] 7 62655 4 10 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1926]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1926_0, step_1926_1, step_1926_2, step_1926_3, step_1926_4, step_1926_5]

theorem empty_1926 : search 185 [57584] 6 15999 5 11 5 9 [1] = [] := by
  rw [shape_1926]
  rw [leaf_1927, empty_1928]
  rfl
