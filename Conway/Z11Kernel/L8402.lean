import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8402 : search 172 [2015584, 3939194, 4122794] 4 919 5 3 5 9 [5, 5, 15] = [] := by
  decide +kernel
