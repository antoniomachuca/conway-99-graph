import Conway.Z11Kernel
import Conway.Z11Kernel.E3864
import Conway.Z11Kernel.E3907
import Conway.Z11Kernel.L3913

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3863 : rowOpen [2015584, 2593514] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_3863_0 : step 0 [2015584, 2593514] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_3863_1 : step 1 [2015584, 2593514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_3863_2 : step 2 [2015584, 2593514] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_3863_3 : step 3 [2015584, 2593514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_3863_4 : step 4 [2015584, 2593514] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_3863_5 : step 5 [2015584, 2593514] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_3863 : search 181 [2015584, 2593514] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 2593514] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 2593514] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 2593514] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3863]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3863_0, step_3863_1, step_3863_2, step_3863_3, step_3863_4, step_3863_5]

theorem empty_3863 : search 181 [2015584, 2593514] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_3863]
  rw [empty_3864, empty_3907, leaf_3913]
  rfl
