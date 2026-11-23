import Conway.Z11Kernel
import Conway.Z11Kernel.L1717
import Conway.Z11Kernel.L1718

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1716 : rowOpen [57584, 5416239] 2 9 10 24 [10, 12] = true := by
  decide +kernel

theorem step_1716_0 : step 0 [57584, 5416239] 2 9 10 24 5 [10, 12] = some (3, 9, 10, 24, 5, [10, 12]) := by
  decide +kernel

theorem step_1716_1 : step 1 [57584, 5416239] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1716_2 : step 2 [57584, 5416239] 2 9 10 24 5 [10, 12] = some (3, 81, 8, 18, 5, [4, 10]) := by
  decide +kernel

theorem step_1716_3 : step 3 [57584, 5416239] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1716_4 : step 4 [57584, 5416239] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1716_5 : step 5 [57584, 5416239] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem shape_1716 : search 181 [57584, 5416239] 2 9 10 24 5 9 [10, 12] =
    (((((search 180 [57584, 5416239] 3 9 10 24 5 9 [10, 12] ++ []) ++ search 180 [57584, 5416239] 3 81 8 18 5 9 [4, 10]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1716]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1716_0, step_1716_1, step_1716_2, step_1716_3, step_1716_4, step_1716_5]

theorem empty_1716 : search 181 [57584, 5416239] 2 9 10 24 5 9 [10, 12] = [] := by
  rw [shape_1716]
  rw [leaf_1717, leaf_1718]
  rfl
