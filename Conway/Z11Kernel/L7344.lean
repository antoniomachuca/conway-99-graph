import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7344 : search 177 [2015584, 2669114] 6 35210 4 4 5 9 [4, 8] = [] := by
  decide +kernel
