import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8805 : search 188 [2015584] 3 158 6 8 5 9 [0] = [] := by
  decide +kernel
