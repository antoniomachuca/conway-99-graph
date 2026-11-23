import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8115 : search 174 [2015584, 679754] 9 663770 4 16 5 9 [4, 0] = [] := by
  decide +kernel
