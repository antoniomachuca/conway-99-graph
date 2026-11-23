import Conway.Z11Kernel
import Conway.Z11Kernel.E5748

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_5747 : prep [2015584, 5625074, 2436914] = some (85, 9, 25, [9, 18, 18]) := by
  decide +kernel

theorem empty_5747 : search 174 [2015584, 5625074] 9 2436914 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 5625074] ++ [2436914]) = [2015584, 5625074, 2436914] := rfl
  rw [happ]
  have hlen : (([2015584, 5625074, 2436914]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_5747]
  rw [search_of_prep_some]
  have hcol : ([2015584, 5625074, 2436914]).length = 3 := rfl
  rw [hcol]
  rw [empty_5748]
