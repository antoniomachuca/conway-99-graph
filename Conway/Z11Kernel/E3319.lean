import Conway.Z11Kernel
import Conway.Z11Kernel.E3320

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_3319 : prep [2015584, 7110074, 951914] = some (115, 9, 23, [9, 19, 17]) := by
  decide +kernel

theorem empty_3319 : search 174 [2015584, 7110074] 9 951914 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 7110074] ++ [951914]) = [2015584, 7110074, 951914] := rfl
  rw [happ]
  have hlen : (([2015584, 7110074, 951914]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_3319]
  rw [search_of_prep_some]
  have hcol : ([2015584, 7110074, 951914]).length = 3 := rfl
  rw [hcol]
  rw [empty_3320]
