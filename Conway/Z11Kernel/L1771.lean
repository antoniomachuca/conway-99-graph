import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1771 : search 182 [57584] 9 3734463 1 5 5 9 [0] = [] := by
  decide +kernel
