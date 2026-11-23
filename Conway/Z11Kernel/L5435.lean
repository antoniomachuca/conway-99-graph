import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5435 : search 174 [2015584, 2436914] 9 586226 3 9 5 9 [3, 3] = [] := by
  decide +kernel
