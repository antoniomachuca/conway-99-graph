import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2080 : search 178 [336194, 2350984] 5 1808 6 18 5 9 [3, 9] = [] := by
  decide +kernel
