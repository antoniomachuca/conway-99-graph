import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8215 : search 176 [2015584, 5377754] 7 24842 7 19 5 9 [7, 9] = [] := by
  decide +kernel
