import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5538 : search 177 [2015584, 7063634] 6 34130 4 6 5 9 [4, 2] = [] := by
  decide +kernel
