import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8779 : search 187 [2015584] 4 38 11 29 5 9 [10] = [] := by
  decide +kernel
