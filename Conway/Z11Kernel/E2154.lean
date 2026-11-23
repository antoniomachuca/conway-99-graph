import Conway.Z11Kernel
import Conway.Z11Kernel.E2155

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_2154 : prep [336194, 3788464] = some (8, 11, 29, [12, 13]) := by
  decide +kernel

theorem empty_2154 : search 182 [336194] 9 3788464 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([336194] ++ [3788464]) = [336194, 3788464] := rfl
  rw [happ]
  have hlen : (([336194, 3788464]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_2154]
  rw [search_of_prep_some]
  have hcol : ([336194, 3788464]).length = 2 := rfl
  rw [hcol]
  rw [empty_2155]
