import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6700 : search 177 [2015584, 3979154] 6 15986 8 22 5 9 [8, 12] = [] := by
  decide +kernel
