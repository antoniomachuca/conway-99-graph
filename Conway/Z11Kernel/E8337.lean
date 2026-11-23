import Conway.Z11Kernel
import Conway.Z11Kernel.E8338

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_8337 : prep [2015584, 2111834, 5950154] = some (55, 9, 23, [9, 17, 19]) := by
  decide +kernel

theorem empty_8337 : search 174 [2015584, 2111834] 9 5950154 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 2111834] ++ [5950154]) = [2015584, 2111834, 5950154] := rfl
  rw [happ]
  have hlen : (([2015584, 2111834, 5950154]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_8337]
  rw [search_of_prep_some]
  have hcol : ([2015584, 2111834, 5950154]).length = 3 := rfl
  rw [hcol]
  rw [empty_8338]
