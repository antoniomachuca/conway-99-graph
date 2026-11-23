import Conway.Z11Kernel
import Conway.Z11Kernel.L4229
import Conway.Z11Kernel.L4230
import Conway.Z11Kernel.E4231
import Conway.Z11Kernel.E4273

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4228 : rowOpen [2015584] 7 155954 5 13 [5] = true := by
  decide +kernel

theorem step_4228_0 : step 0 [2015584] 7 155954 5 13 5 [5] = some (8, 155954, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_4228_1 : step 1 [2015584] 7 155954 5 13 5 [5] = some (8, 435890, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_4228_2 : step 2 [2015584] 7 155954 5 13 5 [5] = some (8, 715826, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4228_3 : step 3 [2015584] 7 155954 5 13 5 [5] = some (8, 995762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4228_4 : step 4 [2015584] 7 155954 5 13 5 [5] = none := by
  decide +kernel

theorem step_4228_5 : step 5 [2015584] 7 155954 5 13 5 [5] = none := by
  decide +kernel

theorem shape_4228 : search 184 [2015584] 7 155954 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 155954 5 13 5 9 [5] ++ search 183 [2015584] 8 435890 4 12 5 9 [4]) ++ search 183 [2015584] 8 715826 3 9 5 9 [3]) ++ search 183 [2015584] 8 995762 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4228]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4228_0, step_4228_1, step_4228_2, step_4228_3, step_4228_4, step_4228_5]

theorem empty_4228 : search 184 [2015584] 7 155954 5 13 5 9 [5] = [] := by
  rw [shape_4228]
  rw [leaf_4229, leaf_4230, empty_4231, empty_4273]
  rfl
