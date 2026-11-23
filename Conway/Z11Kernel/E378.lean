import Conway.Z11Kernel
import Conway.Z11Kernel.E379

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem prep_378 : prep [112014, 5103699] = some (9, 10, 24, [16, 10]) := by
  decide +kernel

theorem empty_378 : search 182 [112014] 9 5103699 0 0 5 9 [0] = [] := by
  rw [search.eq_2]
  rw [if_pos (by decide : (9 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [if_pos (by decide : ((0 == 0 && 0 == 0 && allZero [0]) = true))]
  have happ : ([112014] ++ [5103699]) = [112014, 5103699] := rfl
  rw [happ]
  have hlen : (([112014, 5103699]).length == 9) = false := by decide
  rw [hlen]
  rw [if_neg (by decide : ¬ ((false : Bool) = true))]
  rw [prep_378]
  rw [search_of_prep_some]
  have hcol : ([112014, 5103699]).length = 2 := rfl
  rw [hcol]
  rw [empty_379]
