import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1865 : search 184 [57584] 7 1527 7 17 5 9 [3] = [] := by
  decide +kernel
