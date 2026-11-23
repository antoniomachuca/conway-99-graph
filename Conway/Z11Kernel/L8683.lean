import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8683 : search 183 [2015584] 8 104546 3 5 5 9 [3] = [] := by
  decide +kernel
