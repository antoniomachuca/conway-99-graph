import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4876 : search 177 [2015584, 2443394] 6 35426 3 1 5 9 [3, 3] = [] := by
  decide +kernel
