import Conway.Z11Kernel
import Conway.Z11Kernel.E3227

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_3226 : prep [2015584, 7343354, 718634] = some (115, 9, 23, [9, 19, 17]) := by
  decide +kernel

theorem empty_3226 : search 174 [2015584, 7343354] 9 718634 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 7343354] ++ [718634]) = [2015584, 7343354, 718634] := rfl
  rw [happ]
  have hlen : (([2015584, 7343354, 718634]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_3226]
  rw [search_of_prep_some]
  have hcol : ([2015584, 7343354, 718634]).length = 3 := rfl
  rw [hcol]
  rw [empty_3227]
