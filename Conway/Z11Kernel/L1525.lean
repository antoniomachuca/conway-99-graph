import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1525 : search 180 [2015844, 3695344] 3 3 11 25 5 9 [19, 10] = [] := by
  decide +kernel
