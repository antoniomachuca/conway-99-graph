import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3366 : search 174 [2015584, 2911034] 9 3471338 1 5 5 9 [1, 1] = [] := by
  decide +kernel
