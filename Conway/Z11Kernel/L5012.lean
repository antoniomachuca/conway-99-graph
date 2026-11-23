import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5012 : search 174 [2015584, 2365634] 9 4016738 1 5 5 9 [1, 1] = [] := by
  decide +kernel
