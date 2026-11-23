import Conway.Z11Kernel
import Conway.Z11Kernel.E8664
import Conway.Z11Kernel.L8671
import Conway.Z11Kernel.L8672
import Conway.Z11Kernel.L8673
import Conway.Z11Kernel.L8674

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8663 : rowOpen [2015584, 3976994] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8663_0 : step 0 [2015584, 3976994] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8663_1 : step 1 [2015584, 3976994] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 14]) := by
  decide +kernel

theorem step_8663_2 : step 2 [2015584, 3976994] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 10]) := by
  decide +kernel

theorem step_8663_3 : step 3 [2015584, 3976994] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 6]) := by
  decide +kernel

theorem step_8663_4 : step 4 [2015584, 3976994] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 2]) := by
  decide +kernel

theorem step_8663_5 : step 5 [2015584, 3976994] 3 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_8663 : search 180 [2015584, 3976994] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3976994] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3976994] 4 218 11 29 5 9 [11, 14]) ++ search 179 [2015584, 3976994] 4 434 10 26 5 9 [10, 10]) ++ search 179 [2015584, 3976994] 4 650 9 21 5 9 [9, 6]) ++ search 179 [2015584, 3976994] 4 866 8 14 5 9 [8, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8663]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8663_0, step_8663_1, step_8663_2, step_8663_3, step_8663_4, step_8663_5]

theorem empty_8663 : search 180 [2015584, 3976994] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8663]
  rw [empty_8664, leaf_8671, leaf_8672, leaf_8673, leaf_8674]
  rfl
