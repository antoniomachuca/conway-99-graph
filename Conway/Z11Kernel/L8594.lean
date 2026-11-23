import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8594 : search 178 [2015584, 3983474] 5 2 12 30 5 9 [12, 18] = [] := by
  decide +kernel
