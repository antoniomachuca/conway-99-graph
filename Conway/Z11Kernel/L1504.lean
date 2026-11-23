import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1504 : search 188 [2015844] 3 40 9 17 5 9 [15] = [] := by
  decide +kernel
