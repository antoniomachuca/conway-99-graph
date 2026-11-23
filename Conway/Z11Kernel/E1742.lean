import Conway.Z11Kernel
import Conway.Z11Kernel.L1743
import Conway.Z11Kernel.L1744

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1742 : rowOpen [57584, 2539119] 2 9 10 24 [10, 12] = true := by
  decide +kernel

theorem step_1742_0 : step 0 [57584, 2539119] 2 9 10 24 5 [10, 12] = some (3, 9, 10, 24, 5, [10, 12]) := by
  decide +kernel

theorem step_1742_1 : step 1 [57584, 2539119] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1742_2 : step 2 [57584, 2539119] 2 9 10 24 5 [10, 12] = some (3, 81, 8, 18, 5, [4, 10]) := by
  decide +kernel

theorem step_1742_3 : step 3 [57584, 2539119] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1742_4 : step 4 [57584, 2539119] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem step_1742_5 : step 5 [57584, 2539119] 2 9 10 24 5 [10, 12] = none := by
  decide +kernel

theorem shape_1742 : search 181 [57584, 2539119] 2 9 10 24 5 9 [10, 12] =
    (((((search 180 [57584, 2539119] 3 9 10 24 5 9 [10, 12] ++ []) ++ search 180 [57584, 2539119] 3 81 8 18 5 9 [4, 10]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1742]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1742_0, step_1742_1, step_1742_2, step_1742_3, step_1742_4, step_1742_5]

theorem empty_1742 : search 181 [57584, 2539119] 2 9 10 24 5 9 [10, 12] = [] := by
  rw [shape_1742]
  rw [leaf_1743, leaf_1744]
  rfl
