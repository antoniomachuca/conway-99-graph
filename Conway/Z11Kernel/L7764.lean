import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7764 : search 176 [2015584, 4217834] 7 111674 5 17 5 9 [5, 7] = [] := by
  decide +kernel
