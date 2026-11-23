import Conway.Z11Kernel
import Conway.Z11Kernel.L5925
import Conway.Z11Kernel.L5926
import Conway.Z11Kernel.E5927

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5924 : rowOpen [2015584, 3525554] 8 1177202 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5924_0 : step 0 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = some (9, 1177202, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5924_1 : step 1 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = some (9, 2856818, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5924_2 : step 2 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = some (9, 4536434, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5924_3 : step 3 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5924_4 : step 4 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5924_5 : step 5 [2015584, 3525554] 8 1177202 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5924 : search 175 [2015584, 3525554] 8 1177202 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3525554] 9 1177202 2 4 5 9 [2, 4] ++ search 174 [2015584, 3525554] 9 2856818 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3525554] 9 4536434 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5924]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5924_0, step_5924_1, step_5924_2, step_5924_3, step_5924_4, step_5924_5]

theorem empty_5924 : search 175 [2015584, 3525554] 8 1177202 2 4 5 9 [2, 4] = [] := by
  rw [shape_5924]
  rw [leaf_5925, leaf_5926, empty_5927]
  rfl
