import Conway.Z11Kernel
import Conway.Z11Kernel.L1919
import Conway.Z11Kernel.L1920
import Conway.Z11Kernel.E1921

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1918 : rowOpen [57584] 6 8223 6 14 [2] = true := by
  decide +kernel

theorem step_1918_0 : step 0 [57584] 6 8223 6 14 5 [2] = some (7, 8223, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1918_1 : step 1 [57584] 6 8223 6 14 5 [2] = some (7, 54879, 5, 13, 5, [1]) := by
  decide +kernel

theorem step_1918_2 : step 2 [57584] 6 8223 6 14 5 [2] = some (7, 101535, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1918_3 : step 3 [57584] 6 8223 6 14 5 [2] = none := by
  decide +kernel

theorem step_1918_4 : step 4 [57584] 6 8223 6 14 5 [2] = none := by
  decide +kernel

theorem step_1918_5 : step 5 [57584] 6 8223 6 14 5 [2] = none := by
  decide +kernel

theorem shape_1918 : search 185 [57584] 6 8223 6 14 5 9 [2] =
    (((((search 184 [57584] 7 8223 6 14 5 9 [2] ++ search 184 [57584] 7 54879 5 13 5 9 [1]) ++ search 184 [57584] 7 101535 4 10 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1918]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1918_0, step_1918_1, step_1918_2, step_1918_3, step_1918_4, step_1918_5]

theorem empty_1918 : search 185 [57584] 6 8223 6 14 5 9 [2] = [] := by
  rw [shape_1918]
  rw [leaf_1919, leaf_1920, empty_1921]
  rfl
