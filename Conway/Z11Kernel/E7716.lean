import Conway.Z11Kernel
import Conway.Z11Kernel.L7717
import Conway.Z11Kernel.L7718
import Conway.Z11Kernel.E7719

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7716 : rowOpen [2015584, 5617514] 7 204986 3 5 [3, 7] = true := by
  decide +kernel

theorem step_7716_0 : step 0 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = some (8, 204986, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7716_1 : step 1 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = some (8, 484922, 2, 4, 5, [2, 5]) := by
  decide +kernel

theorem step_7716_2 : step 2 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = some (8, 764858, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7716_3 : step 3 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7716_4 : step 4 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7716_5 : step 5 [2015584, 5617514] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_7716 : search 176 [2015584, 5617514] 7 204986 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 5617514] 8 204986 3 5 5 9 [3, 7] ++ search 175 [2015584, 5617514] 8 484922 2 4 5 9 [2, 5]) ++ search 175 [2015584, 5617514] 8 764858 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7716]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7716_0, step_7716_1, step_7716_2, step_7716_3, step_7716_4, step_7716_5]

theorem empty_7716 : search 176 [2015584, 5617514] 7 204986 3 5 5 9 [3, 7] = [] := by
  rw [shape_7716]
  rw [leaf_7717, leaf_7718, empty_7719]
  rfl
