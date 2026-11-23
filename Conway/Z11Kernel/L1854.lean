import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1854 : search 183 [57584] 8 715623 1 1 5 9 [0] = [] := by
  decide +kernel
