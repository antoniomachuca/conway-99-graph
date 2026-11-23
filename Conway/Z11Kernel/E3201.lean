import Conway.Z11Kernel
import Conway.Z11Kernel.L3202
import Conway.Z11Kernel.L3203
import Conway.Z11Kernel.L3204
import Conway.Z11Kernel.L3205
import Conway.Z11Kernel.E3206

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3201 : rowOpen [2015584] 8 624890 4 16 [4] = true := by
  decide +kernel

theorem step_3201_0 : step 0 [2015584] 8 624890 4 16 5 [4] = some (9, 624890, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_3201_1 : step 1 [2015584] 8 624890 4 16 5 [4] = some (9, 2304506, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_3201_2 : step 2 [2015584] 8 624890 4 16 5 [4] = some (9, 3984122, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_3201_3 : step 3 [2015584] 8 624890 4 16 5 [4] = some (9, 5663738, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_3201_4 : step 4 [2015584] 8 624890 4 16 5 [4] = some (9, 7343354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3201_5 : step 5 [2015584] 8 624890 4 16 5 [4] = none := by
  decide +kernel

theorem shape_3201 : search 183 [2015584] 8 624890 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 624890 4 16 5 9 [4] ++ search 182 [2015584] 9 2304506 3 15 5 9 [3]) ++ search 182 [2015584] 9 3984122 2 12 5 9 [2]) ++ search 182 [2015584] 9 5663738 1 7 5 9 [1]) ++ search 182 [2015584] 9 7343354 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3201]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3201_0, step_3201_1, step_3201_2, step_3201_3, step_3201_4, step_3201_5]

theorem empty_3201 : search 183 [2015584] 8 624890 4 16 5 9 [4] = [] := by
  rw [shape_3201]
  rw [leaf_3202, leaf_3203, leaf_3204, leaf_3205, empty_3206]
  rfl
