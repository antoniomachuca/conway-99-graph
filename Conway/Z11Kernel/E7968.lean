import Conway.Z11Kernel
import Conway.Z11Kernel.L7969
import Conway.Z11Kernel.L7970
import Conway.Z11Kernel.L7971
import Conway.Z11Kernel.L7972
import Conway.Z11Kernel.E7973

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7968 : rowOpen [2015584, 718634] 8 624890 4 16 [4, 0] = true := by
  decide +kernel

theorem step_7968_0 : step 0 [2015584, 718634] 8 624890 4 16 5 [4, 0] = some (9, 624890, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_7968_1 : step 1 [2015584, 718634] 8 624890 4 16 5 [4, 0] = some (9, 2304506, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_7968_2 : step 2 [2015584, 718634] 8 624890 4 16 5 [4, 0] = some (9, 3984122, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_7968_3 : step 3 [2015584, 718634] 8 624890 4 16 5 [4, 0] = some (9, 5663738, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_7968_4 : step 4 [2015584, 718634] 8 624890 4 16 5 [4, 0] = some (9, 7343354, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7968_5 : step 5 [2015584, 718634] 8 624890 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_7968 : search 175 [2015584, 718634] 8 624890 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 718634] 9 624890 4 16 5 9 [4, 0] ++ search 174 [2015584, 718634] 9 2304506 3 15 5 9 [3, 0]) ++ search 174 [2015584, 718634] 9 3984122 2 12 5 9 [2, 0]) ++ search 174 [2015584, 718634] 9 5663738 1 7 5 9 [1, 0]) ++ search 174 [2015584, 718634] 9 7343354 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7968]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7968_0, step_7968_1, step_7968_2, step_7968_3, step_7968_4, step_7968_5]

theorem empty_7968 : search 175 [2015584, 718634] 8 624890 4 16 5 9 [4, 0] = [] := by
  rw [shape_7968]
  rw [leaf_7969, leaf_7970, leaf_7971, leaf_7972, empty_7973]
  rfl
