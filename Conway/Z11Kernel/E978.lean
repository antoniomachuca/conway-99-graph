import Conway.Z11Kernel
import Conway.Z11Kernel.L979
import Conway.Z11Kernel.L980
import Conway.Z11Kernel.E981
import Conway.Z11Kernel.E1487
import Conway.Z11Kernel.L1582

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_978 : rowOpen [] 2 24 10 18 [] = true := by
  decide +kernel

theorem step_978_0 : step 0 [] 2 24 10 18 4 [] = some (3, 24, 10, 18, 0, []) := by
  decide +kernel

theorem step_978_1 : step 1 [] 2 24 10 18 4 [] = some (3, 60, 9, 17, 1, []) := by
  decide +kernel

theorem step_978_2 : step 2 [] 2 24 10 18 4 [] = some (3, 96, 8, 14, 2, []) := by
  decide +kernel

theorem step_978_3 : step 3 [] 2 24 10 18 4 [] = some (3, 132, 7, 9, 3, []) := by
  decide +kernel

theorem step_978_4 : step 4 [] 2 24 10 18 4 [] = some (3, 168, 6, 2, 4, []) := by
  decide +kernel

theorem step_978_5 : step 5 [] 2 24 10 18 4 [] = none := by
  decide +kernel

theorem shape_978 : search 198 [] 2 24 10 18 4 9 [] =
    (((((search 197 [] 3 24 10 18 0 9 [] ++ search 197 [] 3 60 9 17 1 9 []) ++ search 197 [] 3 96 8 14 2 9 []) ++ search 197 [] 3 132 7 9 3 9 []) ++ search 197 [] 3 168 6 2 4 9 []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_978]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_978_0, step_978_1, step_978_2, step_978_3, step_978_4, step_978_5]

theorem empty_978 : search 198 [] 2 24 10 18 4 9 [] = [] := by
  rw [shape_978]
  rw [leaf_979, leaf_980, empty_981, empty_1487, leaf_1582]
  rfl
