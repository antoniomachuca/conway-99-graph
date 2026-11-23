import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8596 : search 178 [2015584, 3983474] 5 2594 10 26 5 9 [10, 16] = [] := by
  decide +kernel
