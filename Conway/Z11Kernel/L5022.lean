import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5022 : search 177 [2015584, 2365634] 6 19874 5 13 5 9 [5, 3] = [] := by
  decide +kernel
