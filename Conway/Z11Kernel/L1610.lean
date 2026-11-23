import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1610 : search 186 [57584] 5 219 10 24 5 9 [11] = [] := by
  decide +kernel
