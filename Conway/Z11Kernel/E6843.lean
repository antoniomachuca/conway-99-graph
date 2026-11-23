import Conway.Z11Kernel
import Conway.Z11Kernel.L6844
import Conway.Z11Kernel.L6845
import Conway.Z11Kernel.E6846
import Conway.Z11Kernel.L6868
import Conway.Z11Kernel.L6869
import Conway.Z11Kernel.L6870

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6843 : rowOpen [2015584, 3706994] 5 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6843_0 : step 0 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6843_1 : step 1 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 8210, 9, 25, 5, [9, 12]) := by
  decide +kernel

theorem step_6843_2 : step 2 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 15986, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6843_3 : step 3 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 23762, 7, 17, 5, [7, 8]) := by
  decide +kernel

theorem step_6843_4 : step 4 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 31538, 6, 10, 5, [6, 6]) := by
  decide +kernel

theorem step_6843_5 : step 5 [2015584, 3706994] 5 434 10 26 5 [10, 14] = some (6, 39314, 5, 1, 5, [5, 4]) := by
  decide +kernel

theorem shape_6843 : search 178 [2015584, 3706994] 5 434 10 26 5 9 [10, 14] =
    (((((search 177 [2015584, 3706994] 6 434 10 26 5 9 [10, 14] ++ search 177 [2015584, 3706994] 6 8210 9 25 5 9 [9, 12]) ++ search 177 [2015584, 3706994] 6 15986 8 22 5 9 [8, 10]) ++ search 177 [2015584, 3706994] 6 23762 7 17 5 9 [7, 8]) ++ search 177 [2015584, 3706994] 6 31538 6 10 5 9 [6, 6]) ++ search 177 [2015584, 3706994] 6 39314 5 1 5 9 [5, 4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6843]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6843_0, step_6843_1, step_6843_2, step_6843_3, step_6843_4, step_6843_5]

theorem empty_6843 : search 178 [2015584, 3706994] 5 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6843]
  rw [leaf_6844, leaf_6845, empty_6846, leaf_6868, leaf_6869, leaf_6870]
  rfl
