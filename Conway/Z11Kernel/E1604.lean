import Conway.Z11Kernel
import Conway.Z11Kernel.E1605

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1604 : prep [57584] = some (3, 11, 25, [13]) := by
  decide +kernel

theorem empty_1604 : search 191 [] 9 57584 0 0 0 9 [] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero []) = true))]
  have happ : ([] ++ [57584]) = [57584] := rfl
  rw [happ]
  have hlen : (([57584]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1604]
  rw [search_of_prep_some]
  have hcol : ([57584]).length = 1 := rfl
  rw [hcol]
  rw [empty_1605]
