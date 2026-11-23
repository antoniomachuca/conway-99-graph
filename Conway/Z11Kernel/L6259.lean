import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6259 : search 171 [2015584, 4063394, 3998594] 5 2677 7 21 5 9 [7, 12, 16] = [] := by
  decide +kernel
