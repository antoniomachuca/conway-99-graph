import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8791 : search 187 [2015584] 4 1154 5 1 5 9 [3] = [] := by
  decide +kernel
