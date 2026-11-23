import Conway.Z11Kernel
import Conway.Z11Kernel.L1724
import Conway.Z11Kernel.L1725

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1723 : rowOpen [57584, 2616879] 2 9 10 24 [10, 12] = true := by
  decide +kernel

theorem step_1723_0 : step 0 [57584, 2616879] 2 9 10 24 5 [10, 12] = some (3, 9, 10, 24, 5, [10, 12]) := by
  decide +kernel

theorem step_1723_1 : step 1 [57584, 2616879] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1723_2 : step 2 [57584, 2616879] 2 9 10 24 5 [10, 12] = some (3, 81, 8, 18, 5, [4, 10]) := by
  decide +kernel

theorem step_1723_3 : step 3 [57584, 2616879] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1723_4 : step 4 [57584, 2616879] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1723_5 : step 5 [57584, 2616879] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem shape_1723 : search 181 [57584, 2616879] 2 9 10 24 5 9 [10, 12] =
    (((((search 180 [57584, 2616879] 3 9 10 24 5 9 [10, 12] ++ []) ++ search 180 [57584, 2616879] 3 81 8 18 5 9 [4, 10]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1723]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1723_0, step_1723_1, step_1723_2, step_1723_3, step_1723_4, step_1723_5]

theorem empty_1723 : search 181 [57584, 2616879] 2 9 10 24 5 9 [10, 12] = [] := by
  rw [shape_1723]
  rw [leaf_1724, leaf_1725]
  rfl
