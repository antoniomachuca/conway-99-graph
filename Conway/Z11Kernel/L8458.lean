import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8458 : search 177 [2015584, 3472634] 6 24842 7 19 5 9 [7, 6] = [] := by
  decide +kernel
