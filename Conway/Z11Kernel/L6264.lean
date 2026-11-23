import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6264 : search 172 [2015584, 4063394, 3998594] 4 949 5 5 5 9 [5, 10, 10] = [] := by
  decide +kernel
