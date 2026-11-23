import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3945 : search 171 [2015584, 2126954, 5935034] 5 4003 6 14 5 9 [6, 10, 14] = [] := by
  decide +kernel
