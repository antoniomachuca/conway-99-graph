import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7345 : search 178 [2015584, 2669114] 5 5402 7 13 5 9 [7, 11] = [] := by
  decide +kernel
