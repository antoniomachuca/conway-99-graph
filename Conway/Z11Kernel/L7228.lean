import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7228 : search 171 [2015584, 5935034, 2126954] 5 5671 3 1 5 9 [3, 7, 5] = [] := by
  decide +kernel
