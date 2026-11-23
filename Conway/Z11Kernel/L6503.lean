import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6503 : search 171 [2015584, 3519074, 4542914] 5 6565 4 0 5 9 [4, 3, 13] = [] := by
  decide +kernel
