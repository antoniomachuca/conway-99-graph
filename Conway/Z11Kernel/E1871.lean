import Conway.Z11Kernel
import Conway.Z11Kernel.L1872
import Conway.Z11Kernel.L1873
import Conway.Z11Kernel.E1874

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1871 : rowOpen [57584] 8 701367 2 4 [0] = true := by
  decide +kernel

theorem step_1871_0 : step 0 [57584] 8 701367 2 4 5 [0] = some (9, 701367, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1871_1 : step 1 [57584] 8 701367 2 4 5 [0] = some (9, 2380983, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_1871_2 : step 2 [57584] 8 701367 2 4 5 [0] = some (9, 4060599, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1871_3 : step 3 [57584] 8 701367 2 4 5 [0] = none := by
  decide +kernel

theorem step_1871_4 : step 4 [57584] 8 701367 2 4 5 [0] = none := by
  decide +kernel

theorem step_1871_5 : step 5 [57584] 8 701367 2 4 5 [0] = none := by
  decide +kernel

theorem shape_1871 : search 183 [57584] 8 701367 2 4 5 9 [0] =
    (((((search 182 [57584] 9 701367 2 4 5 9 [0] ++ search 182 [57584] 9 2380983 1 3 5 9 [0]) ++ search 182 [57584] 9 4060599 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1871]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1871_0, step_1871_1, step_1871_2, step_1871_3, step_1871_4, step_1871_5]

theorem empty_1871 : search 183 [57584] 8 701367 2 4 5 9 [0] = [] := by
  rw [shape_1871]
  rw [leaf_1872, leaf_1873, empty_1874]
  rfl
