import Conway.Z11Kernel
import Conway.Z11Kernel.E1935
import Conway.Z11Kernel.E1942

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1934 : rowOpen [57584] 5 1743 6 14 [1] = true := by
  decide +kernel

theorem step_1934_0 : step 0 [57584] 5 1743 6 14 5 [1] = some (6, 1743, 6, 14, 5, [1]) := by
  decide +kernel

theorem step_1934_1 : step 1 [57584] 5 1743 6 14 5 [1] = some (6, 9519, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1934_2 : step 2 [57584] 5 1743 6 14 5 [1] = none := by
  decide +kernel

theorem step_1934_3 : step 3 [57584] 5 1743 6 14 5 [1] = none := by
  decide +kernel

theorem step_1934_4 : step 4 [57584] 5 1743 6 14 5 [1] = none := by
  decide +kernel

theorem step_1934_5 : step 5 [57584] 5 1743 6 14 5 [1] = none := by
  decide +kernel

theorem shape_1934 : search 186 [57584] 5 1743 6 14 5 9 [1] =
    (((((search 185 [57584] 6 1743 6 14 5 9 [1] ++ search 185 [57584] 6 9519 5 13 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1934]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1934_0, step_1934_1, step_1934_2, step_1934_3, step_1934_4, step_1934_5]

theorem empty_1934 : search 186 [57584] 5 1743 6 14 5 9 [1] = [] := by
  rw [shape_1934]
  rw [empty_1935, empty_1942]
  rfl
