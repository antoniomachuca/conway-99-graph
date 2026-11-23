import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8784 : search 187 [2015584] 4 1118 6 4 5 9 [5] = [] := by
  decide +kernel
