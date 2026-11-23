import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1527 : search 180 [2015844, 3695344] 3 147 7 5 5 9 [7, 10] = [] := by
  decide +kernel
