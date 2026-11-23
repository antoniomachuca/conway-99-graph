import Conway.Z11Kernel
import Conway.Z11Kernel.E638

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_637 : prep [337734] = some (3, 11, 25, [19]) := by
  decide +kernel

theorem empty_637 : search 191 [] 9 337734 0 0 0 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [337734]) = [337734] := rfl
  rw [happ]
  have hlen : (([337734]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_637]
  rw [search_of_prep_some]
  have hcol : ([337734]).length = 1 := rfl
  rw [hcol]
  rw [empty_638]
