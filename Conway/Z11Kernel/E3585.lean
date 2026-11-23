import Conway.Z11Kernel
import Conway.Z11Kernel.L3586
import Conway.Z11Kernel.L3587
import Conway.Z11Kernel.L3588
import Conway.Z11Kernel.E3589
import Conway.Z11Kernel.L3620
import Conway.Z11Kernel.L3621

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3585 : rowOpen [2015584, 2366714] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_3585_0 : step 0 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_3585_1 : step 1 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_3585_2 : step 2 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_3585_3 : step 3 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3585_4 : step 4 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_3585_5 : step 5 [2015584, 2366714] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_3585 : search 180 [2015584, 2366714] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2366714] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2366714] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 2366714] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 2366714] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 2366714] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 2366714] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3585]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3585_0, step_3585_1, step_3585_2, step_3585_3, step_3585_4, step_3585_5]

theorem empty_3585 : search 180 [2015584, 2366714] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_3585]
  rw [leaf_3586, leaf_3587, leaf_3588, empty_3589, leaf_3620, leaf_3621]
  rfl
