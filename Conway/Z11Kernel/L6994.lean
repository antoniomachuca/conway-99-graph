import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6994 : search 177 [2015584, 5708234] 6 13178 6 12 5 9 [6, 13] = [] := by
  decide +kernel
