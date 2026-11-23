import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1999 : search 187 [57584] 4 483 6 14 5 9 [0] = [] := by
  decide +kernel
