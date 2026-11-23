import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7062 : search 177 [2015584, 4308554] 6 28730 4 4 5 9 [4, 9] = [] := by
  decide +kernel
