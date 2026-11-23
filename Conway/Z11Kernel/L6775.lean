import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6775 : search 177 [2015584, 3745874] 6 39314 5 1 5 9 [5, 9] = [] := by
  decide +kernel
