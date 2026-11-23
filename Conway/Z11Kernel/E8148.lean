import Conway.Z11Kernel
import Conway.Z11Kernel.E8149

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_8148 : prep [2015584, 4016954] = some (2, 12, 30, [12, 18]) := by
  decide +kernel

theorem empty_8148 : search 182 [2015584] 9 4016954 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([2015584] ++ [4016954]) = [2015584, 4016954] := rfl
  rw [happ]
  have hlen : (([2015584, 4016954]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_8148]
  rw [search_of_prep_some]
  have hcol : ([2015584, 4016954]).length = 2 := rfl
  rw [hcol]
  rw [empty_8149]
