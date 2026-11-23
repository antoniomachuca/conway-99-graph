import Conway.Z11Kernel
import Conway.Z11Kernel.E2392

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_2391 : prep [2015584] = some (2, 12, 30, [12]) := by
  decide +kernel

theorem empty_2391 : search 191 [] 9 2015584 0 0 1 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [2015584]) = [2015584] := rfl
  rw [happ]
  have hlen : (([2015584]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_2391]
  rw [search_of_prep_some]
  have hcol : ([2015584]).length = 1 := rfl
  rw [hcol]
  rw [empty_2392]
