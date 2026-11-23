import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8624 : search 178 [2015584, 3750194] 5 5186 8 14 5 9 [8, 14] = [] := by
  decide +kernel
