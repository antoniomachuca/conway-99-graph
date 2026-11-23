import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3468 : search 175 [2015584, 2444474] 8 858602 2 4 5 9 [2, 1] = [] := by
  decide +kernel
