import Conway.Z11Kernel
import Conway.Z11Kernel.L2473
import Conway.Z11Kernel.L2474
import Conway.Z11Kernel.E2475
import Conway.Z11Kernel.E2517
import Conway.Z11Kernel.L2539

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2472 : rowOpen [2015584] 6 25922 7 17 [7] = true := by
  decide +kernel

theorem step_2472_0 : step 0 [2015584] 6 25922 7 17 5 [7] = some (7, 25922, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_2472_1 : step 1 [2015584] 6 25922 7 17 5 [7] = some (7, 72578, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_2472_2 : step 2 [2015584] 6 25922 7 17 5 [7] = some (7, 119234, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2472_3 : step 3 [2015584] 6 25922 7 17 5 [7] = some (7, 165890, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2472_4 : step 4 [2015584] 6 25922 7 17 5 [7] = some (7, 212546, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_2472_5 : step 5 [2015584] 6 25922 7 17 5 [7] = none := by
  decide +kernel

theorem shape_2472 : search 185 [2015584] 6 25922 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 25922 7 17 5 9 [7] ++ search 184 [2015584] 7 72578 6 16 5 9 [6]) ++ search 184 [2015584] 7 119234 5 13 5 9 [5]) ++ search 184 [2015584] 7 165890 4 8 5 9 [4]) ++ search 184 [2015584] 7 212546 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2472]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2472_0, step_2472_1, step_2472_2, step_2472_3, step_2472_4, step_2472_5]

theorem empty_2472 : search 185 [2015584] 6 25922 7 17 5 9 [7] = [] := by
  rw [shape_2472]
  rw [leaf_2473, leaf_2474, empty_2475, empty_2517, leaf_2539]
  rfl
