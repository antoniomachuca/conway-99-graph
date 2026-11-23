import Conway.Z11Kernel
import Conway.Z11Kernel.E7157

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_7156 : prep [2015584, 4036394, 4025594] = some (55, 9, 23, [9, 17, 19]) := by
  decide +kernel

theorem empty_7156 : search 174 [2015584, 4036394] 9 4025594 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 4036394] ++ [4025594]) = [2015584, 4036394, 4025594] := rfl
  rw [happ]
  have hlen : (([2015584, 4036394, 4025594]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_7156]
  rw [search_of_prep_some]
  have hcol : ([2015584, 4036394, 4025594]).length = 3 := rfl
  rw [hcol]
  rw [empty_7157]
