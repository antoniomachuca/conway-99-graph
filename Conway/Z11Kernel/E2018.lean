import Conway.Z11Kernel
import Conway.Z11Kernel.E2019

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_2018 : prep [336194] = some (4, 10, 18, [10]) := by
  decide +kernel

theorem empty_2018 : search 191 [] 9 336194 0 0 0 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [336194]) = [336194] := rfl
  rw [happ]
  have hlen : (([336194]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_2018]
  rw [search_of_prep_some]
  have hcol : ([336194]).length = 1 := rfl
  rw [hcol]
  rw [empty_2019]
