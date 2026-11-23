import Conway.Z11Kernel
import Conway.Z11Kernel.E1780

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1779 : rowOpen [57584] 6 17535 4 10 [0] = true := by
  decide +kernel

theorem step_1779_0 : step 0 [57584] 6 17535 4 10 5 [0] = some (7, 17535, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1779_1 : step 1 [57584] 6 17535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1779_2 : step 2 [57584] 6 17535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1779_3 : step 3 [57584] 6 17535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1779_4 : step 4 [57584] 6 17535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1779_5 : step 5 [57584] 6 17535 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1779 : search 185 [57584] 6 17535 4 10 5 9 [0] =
    (((((search 184 [57584] 7 17535 4 10 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1779]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1779_0, step_1779_1, step_1779_2, step_1779_3, step_1779_4, step_1779_5]

theorem empty_1779 : search 185 [57584] 6 17535 4 10 5 9 [0] = [] := by
  rw [shape_1779]
  rw [empty_1780]
  rfl
