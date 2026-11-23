import Conway.Z11Kernel
import Conway.Z11Kernel.L3147
import Conway.Z11Kernel.L3148
import Conway.Z11Kernel.E3149

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3146 : rowOpen [2015584] 7 197210 4 8 [4] = true := by
  decide +kernel

theorem step_3146_0 : step 0 [2015584] 7 197210 4 8 5 [4] = some (8, 197210, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_3146_1 : step 1 [2015584] 7 197210 4 8 5 [4] = some (8, 477146, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_3146_2 : step 2 [2015584] 7 197210 4 8 5 [4] = some (8, 757082, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3146_3 : step 3 [2015584] 7 197210 4 8 5 [4] = none := by
  decide +kernel

theorem step_3146_4 : step 4 [2015584] 7 197210 4 8 5 [4] = none := by
  decide +kernel

theorem step_3146_5 : step 5 [2015584] 7 197210 4 8 5 [4] = none := by
  decide +kernel

theorem shape_3146 : search 184 [2015584] 7 197210 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 197210 4 8 5 9 [4] ++ search 183 [2015584] 8 477146 3 7 5 9 [3]) ++ search 183 [2015584] 8 757082 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3146]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3146_0, step_3146_1, step_3146_2, step_3146_3, step_3146_4, step_3146_5]

theorem empty_3146 : search 184 [2015584] 7 197210 4 8 5 9 [4] = [] := by
  rw [shape_3146]
  rw [leaf_3147, leaf_3148, empty_3149]
  rfl
