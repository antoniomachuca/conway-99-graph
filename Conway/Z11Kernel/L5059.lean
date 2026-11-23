import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5059 : search 176 [2015584, 5974994] 7 80786 3 5 5 9 [3, 8] = [] := by
  decide +kernel
