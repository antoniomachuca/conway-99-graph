import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1784 : search 182 [57584] 9 1977087 2 8 5 9 [0] = [] := by
  decide +kernel
