import Conway.Z11Kernel
import Conway.Z11Kernel.E1263

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1262 : prep [345264, 3701644] = some (8, 11, 29, [16, 11]) := by
  decide +kernel

theorem empty_1262 : search 182 [345264] 9 3701644 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([345264] ++ [3701644]) = [345264, 3701644] := rfl
  rw [happ]
  have hlen : (([345264, 3701644]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1262]
  rw [search_of_prep_some]
  have hcol : ([345264, 3701644]).length = 2 := rfl
  rw [hcol]
  rw [empty_1263]
