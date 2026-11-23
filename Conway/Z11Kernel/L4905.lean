import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4905 : search 176 [2015584, 3998594] 7 50978 6 16 5 9 [6, 10] = [] := by
  decide +kernel
