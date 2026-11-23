import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6099 : search 176 [2015584, 2086994] 7 3026 8 22 5 9 [8, 10] = [] := by
  decide +kernel
