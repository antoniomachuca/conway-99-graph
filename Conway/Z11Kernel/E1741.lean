import Conway.Z11Kernel
import Conway.Z11Kernel.E1742

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_1741 : prep [57584, 2539119] = some (9, 10, 24, [10, 12]) := by
  decide +kernel

theorem empty_1741 : search 182 [57584] 9 2539119 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([57584] ++ [2539119]) = [57584, 2539119] := rfl
  rw [happ]
  have hlen : (([57584, 2539119]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_1741]
  rw [search_of_prep_some]
  have hcol : ([57584, 2539119]).length = 2 := rfl
  rw [hcol]
  rw [empty_1742]
