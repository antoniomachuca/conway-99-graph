import Conway.Z11Kernel
import Conway.Z11Kernel.E1547

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1546 : prep [2015844, 3974884] = some (9, 10, 24, [15, 7]) := by
  decide +kernel

theorem empty_1546 : search 182 [2015844] 9 3974884 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([2015844] ++ [3974884]) = [2015844, 3974884] := rfl
  rw [happ]
  have hlen : (([2015844, 3974884]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1546]
  rw [search_of_prep_some]
  have hcol : ([2015844, 3974884]).length = 2 := rfl
  rw [hcol]
  rw [empty_1547]
