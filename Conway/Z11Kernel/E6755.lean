import Conway.Z11Kernel
import Conway.Z11Kernel.L6756
import Conway.Z11Kernel.L6757
import Conway.Z11Kernel.L6758
import Conway.Z11Kernel.E6759

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6755 : rowOpen [2015584, 3745874] 7 117074 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6755_0 : step 0 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = some (8, 117074, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6755_1 : step 1 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = some (8, 397010, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_6755_2 : step 2 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = some (8, 676946, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_6755_3 : step 3 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = some (8, 956882, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6755_4 : step 4 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6755_5 : step 5 [2015584, 3745874] 7 117074 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6755 : search 176 [2015584, 3745874] 7 117074 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3745874] 8 117074 5 13 5 9 [5, 7] ++ search 175 [2015584, 3745874] 8 397010 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3745874] 8 676946 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3745874] 8 956882 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6755]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6755_0, step_6755_1, step_6755_2, step_6755_3, step_6755_4, step_6755_5]

theorem empty_6755 : search 176 [2015584, 3745874] 7 117074 5 13 5 9 [5, 7] = [] := by
  rw [shape_6755]
  rw [leaf_6756, leaf_6757, leaf_6758, empty_6759]
  rfl
