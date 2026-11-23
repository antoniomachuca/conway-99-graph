import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4862 : search 175 [2015584, 2443394] 8 19874 5 13 5 9 [5, 7] = [] := by
  decide +kernel
