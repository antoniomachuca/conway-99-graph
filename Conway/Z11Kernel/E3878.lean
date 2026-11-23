import Conway.Z11Kernel
import Conway.Z11Kernel.L3879
import Conway.Z11Kernel.L3880
import Conway.Z11Kernel.L3881
import Conway.Z11Kernel.E3882

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3878 : rowOpen [2015584, 2593514] 8 429626 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3878_0 : step 0 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = some (9, 429626, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3878_1 : step 1 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = some (9, 2109242, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3878_2 : step 2 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = some (9, 3788858, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3878_3 : step 3 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = some (9, 5468474, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3878_4 : step 4 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3878_5 : step 5 [2015584, 2593514] 8 429626 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3878 : search 175 [2015584, 2593514] 8 429626 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2593514] 9 429626 3 9 5 9 [3, 3] ++ search 174 [2015584, 2593514] 9 2109242 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2593514] 9 3788858 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2593514] 9 5468474 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3878]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3878_0, step_3878_1, step_3878_2, step_3878_3, step_3878_4, step_3878_5]

theorem empty_3878 : search 175 [2015584, 2593514] 8 429626 3 9 5 9 [3, 3] = [] := by
  rw [shape_3878]
  rw [leaf_3879, leaf_3880, leaf_3881, empty_3882]
  rfl
