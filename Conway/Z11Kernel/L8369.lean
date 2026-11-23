import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8369 : search 183 [2015584] 8 300026 3 7 5 9 [3] = [] := by
  decide +kernel
