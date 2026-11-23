import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3564 : search 172 [2015584, 3766394, 4295594] 4 547 7 17 5 9 [7, 17, 11] = [] := by
  decide +kernel
