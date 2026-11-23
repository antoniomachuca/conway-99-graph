import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1862 : search 185 [57584] 6 31335 4 2 5 9 [1] = [] := by
  decide +kernel
