import Conway.Z11Kernel
import Conway.Z11Kernel.E1524

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1523 : prep [2015844, 3695344] = some (3, 11, 25, [19, 10]) := by
  decide +kernel

theorem empty_1523 : search 182 [2015844] 9 3695344 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([2015844] ++ [3695344]) = [2015844, 3695344] := rfl
  rw [happ]
  have hlen : (([2015844, 3695344]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1523]
  rw [search_of_prep_some]
  have hcol : ([2015844, 3695344]).length = 2 := rfl
  rw [hcol]
  rw [empty_1524]
