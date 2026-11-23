import Conway.Z11Kernel
import Conway.Z11Kernel.L6749
import Conway.Z11Kernel.L6750
import Conway.Z11Kernel.L6751
import Conway.Z11Kernel.E6752
import Conway.Z11Kernel.L6774
import Conway.Z11Kernel.L6775

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6748 : rowOpen [2015584, 3745874] 5 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6748_0 : step 0 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6748_1 : step 1 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 8210, 9, 25, 5, [9, 13]) := by
  decide +kernel

theorem step_6748_2 : step 2 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 15986, 8, 22, 5, [8, 12]) := by
  decide +kernel

theorem step_6748_3 : step 3 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 23762, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_6748_4 : step 4 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 31538, 6, 10, 5, [6, 10]) := by
  decide +kernel

theorem step_6748_5 : step 5 [2015584, 3745874] 5 434 10 26 5 [10, 14] = some (6, 39314, 5, 1, 5, [5, 9]) := by
  decide +kernel

theorem shape_6748 : search 178 [2015584, 3745874] 5 434 10 26 5 9 [10, 14] =
    (((((search 177 [2015584, 3745874] 6 434 10 26 5 9 [10, 14] ++ search 177 [2015584, 3745874] 6 8210 9 25 5 9 [9, 13]) ++ search 177 [2015584, 3745874] 6 15986 8 22 5 9 [8, 12]) ++ search 177 [2015584, 3745874] 6 23762 7 17 5 9 [7, 11]) ++ search 177 [2015584, 3745874] 6 31538 6 10 5 9 [6, 10]) ++ search 177 [2015584, 3745874] 6 39314 5 1 5 9 [5, 9]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6748]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6748_0, step_6748_1, step_6748_2, step_6748_3, step_6748_4, step_6748_5]

theorem empty_6748 : search 178 [2015584, 3745874] 5 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6748]
  rw [leaf_6749, leaf_6750, leaf_6751, empty_6752, leaf_6774, leaf_6775]
  rfl
