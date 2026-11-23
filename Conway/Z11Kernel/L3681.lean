import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3681 : search 179 [2015584, 5937194] 4 290 9 23 5 9 [7, 17] = [] := by
  decide +kernel
