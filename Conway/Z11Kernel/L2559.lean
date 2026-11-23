import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2559 : search 179 [2015584, 5711474] 4 218 11 29 5 9 [11, 18] = [] := by
  decide +kernel
