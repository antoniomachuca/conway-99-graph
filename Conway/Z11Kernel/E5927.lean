import Conway.Z11Kernel
import Conway.Z11Kernel.E5928

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_5927 : prep [2015584, 3525554, 4536434] = some (85, 9, 25, [9, 18, 18]) := by
  decide +kernel

theorem empty_5927 : search 174 [2015584, 3525554] 9 4536434 0 0 5 9 [0, 0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0, 0]) = true))]
  have happ : ([2015584, 3525554] ++ [4536434]) = [2015584, 3525554, 4536434] := rfl
  rw [happ]
  have hlen : (([2015584, 3525554, 4536434]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_5927]
  rw [search_of_prep_some]
  have hcol : ([2015584, 3525554, 4536434]).length = 3 := rfl
  rw [hcol]
  rw [empty_5928]
