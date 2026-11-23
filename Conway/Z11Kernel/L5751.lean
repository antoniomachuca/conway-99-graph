import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5751 : search 172 [2015584, 5625074, 2436914] 4 949 5 5 5 9 [5, 10, 10] = [] := by
  decide +kernel
