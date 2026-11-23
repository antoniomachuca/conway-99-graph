import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3457 : search 174 [2015584, 2444474] 9 3937898 1 5 5 9 [1, 1] = [] := by
  decide +kernel
