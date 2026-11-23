import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5199 : search 177 [2015584, 7335794] 6 10802 7 21 5 9 [7, 9] = [] := by
  decide +kernel
