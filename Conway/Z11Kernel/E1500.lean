import Conway.Z11Kernel
import Conway.Z11Kernel.E1501

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1500 : prep [2015844] = some (4, 10, 18, [18]) := by
  decide +kernel

theorem empty_1500 : search 191 [] 9 2015844 0 0 1 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [2015844]) = [2015844] := rfl
  rw [happ]
  have hlen : (([2015844]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1500]
  rw [search_of_prep_some]
  have hcol : ([2015844]).length = 1 := rfl
  rw [hcol]
  rw [empty_1501]
