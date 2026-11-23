import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7931 : search 172 [2015584, 3517994, 4543994] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  decide +kernel
