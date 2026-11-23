import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3278 : search 175 [2015584, 4543994] 8 438698 1 3 5 9 [1, 0] = [] := by
  decide +kernel
