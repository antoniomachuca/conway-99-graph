import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1708 : search 184 [57584] 7 50799 5 13 5 9 [1] = [] := by
  decide +kernel
