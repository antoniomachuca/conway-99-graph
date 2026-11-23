import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4897 : search 179 [2015584, 3998594] 4 218 11 29 5 9 [11, 16] = [] := by
  decide +kernel
