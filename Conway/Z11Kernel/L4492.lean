import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4492 : search 178 [2015584, 7381154] 5 1730 9 25 5 9 [9, 13] = [] := by
  decide +kernel
