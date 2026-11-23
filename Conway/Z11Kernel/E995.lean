import Conway.Z11Kernel
import Conway.Z11Kernel.E996

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_995 : prep [345264] = some (4, 10, 18, [18]) := by
  decide +kernel

theorem empty_995 : search 191 [] 9 345264 0 0 0 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [345264]) = [345264] := rfl
  rw [happ]
  have hlen : (([345264]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_995]
  rw [search_of_prep_some]
  have hcol : ([345264]).length = 1 := rfl
  rw [hcol]
  rw [empty_996]
