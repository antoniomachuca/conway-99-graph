import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7729 : search 172 [2015584, 5617514, 2444474] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  decide +kernel
