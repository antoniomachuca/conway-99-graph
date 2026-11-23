import Conway.Z11Kernel
import Conway.Z11Kernel.L3388
import Conway.Z11Kernel.E3389
import Conway.Z11Kernel.E3436

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3387 : rowOpen [2015584] 7 204986 3 5 [3] = true := by
  decide +kernel

theorem step_3387_0 : step 0 [2015584] 7 204986 3 5 5 [3] = some (8, 204986, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_3387_1 : step 1 [2015584] 7 204986 3 5 5 [3] = some (8, 484922, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3387_2 : step 2 [2015584] 7 204986 3 5 5 [3] = some (8, 764858, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3387_3 : step 3 [2015584] 7 204986 3 5 5 [3] = none := by
  decide +kernel

theorem step_3387_4 : step 4 [2015584] 7 204986 3 5 5 [3] = none := by
  decide +kernel

theorem step_3387_5 : step 5 [2015584] 7 204986 3 5 5 [3] = none := by
  decide +kernel

theorem shape_3387 : search 184 [2015584] 7 204986 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 204986 3 5 5 9 [3] ++ search 183 [2015584] 8 484922 2 4 5 9 [2]) ++ search 183 [2015584] 8 764858 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3387]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3387_0, step_3387_1, step_3387_2, step_3387_3, step_3387_4, step_3387_5]

theorem empty_3387 : search 184 [2015584] 7 204986 3 5 5 9 [3] = [] := by
  rw [shape_3387]
  rw [leaf_3388, empty_3389, empty_3436]
  rfl
