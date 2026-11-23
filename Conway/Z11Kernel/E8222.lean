import Conway.Z11Kernel
import Conway.Z11Kernel.L8223
import Conway.Z11Kernel.E8224

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8222 : rowOpen [2015584, 5377754] 8 1004618 1 1 [1, 3] = true := by
  decide +kernel

theorem step_8222_0 : step 0 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = some (9, 1004618, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_8222_1 : step 1 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = some (9, 2684234, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8222_2 : step 2 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_8222_3 : step 3 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_8222_4 : step 4 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_8222_5 : step 5 [2015584, 5377754] 8 1004618 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_8222 : search 175 [2015584, 5377754] 8 1004618 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5377754] 9 1004618 1 1 5 9 [1, 3] ++ search 174 [2015584, 5377754] 9 2684234 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8222]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8222_0, step_8222_1, step_8222_2, step_8222_3, step_8222_4, step_8222_5]

theorem empty_8222 : search 175 [2015584, 5377754] 8 1004618 1 1 5 9 [1, 3] = [] := by
  rw [shape_8222]
  rw [leaf_8223, empty_8224]
  rfl
