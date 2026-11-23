import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6446 : search 176 [2015584, 952994] 7 63938 6 20 5 9 [6, 5] = [] := by
  decide +kernel
