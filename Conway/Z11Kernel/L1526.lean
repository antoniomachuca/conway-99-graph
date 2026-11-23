import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1526 : search 180 [2015844, 3695344] 3 75 9 19 5 9 [13, 10] = [] := by
  decide +kernel
