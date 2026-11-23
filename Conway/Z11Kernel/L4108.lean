import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4108 : search 171 [2015584, 3753434, 4308554] 5 4003 6 14 5 9 [6, 7, 17] = [] := by
  decide +kernel
