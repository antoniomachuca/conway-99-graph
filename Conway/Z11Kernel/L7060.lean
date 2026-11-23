import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7060 : search 175 [2015584, 4308554] 8 674138 1 1 5 9 [1, 1] = [] := by
  decide +kernel
