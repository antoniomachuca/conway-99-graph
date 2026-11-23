import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7726 : search 171 [2015584, 5617514, 2444474] 5 2647 7 19 5 9 [7, 13, 15] = [] := by
  decide +kernel
