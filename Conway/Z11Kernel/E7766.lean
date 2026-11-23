import Conway.Z11Kernel
import Conway.Z11Kernel.L7767
import Conway.Z11Kernel.E7768
import Conway.Z11Kernel.L7781

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7766 : rowOpen [2015584, 4217834] 7 204986 3 5 [3, 7] = true := by
  decide +kernel

theorem step_7766_0 : step 0 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = some (8, 204986, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7766_1 : step 1 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = some (8, 484922, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7766_2 : step 2 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = some (8, 764858, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_7766_3 : step 3 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7766_4 : step 4 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7766_5 : step 5 [2015584, 4217834] 7 204986 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_7766 : search 176 [2015584, 4217834] 7 204986 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4217834] 8 204986 3 5 5 9 [3, 7] ++ search 175 [2015584, 4217834] 8 484922 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4217834] 8 764858 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7766]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7766_0, step_7766_1, step_7766_2, step_7766_3, step_7766_4, step_7766_5]

theorem empty_7766 : search 176 [2015584, 4217834] 7 204986 3 5 5 9 [3, 7] = [] := by
  rw [shape_7766]
  rw [leaf_7767, empty_7768, leaf_7781]
  rfl
