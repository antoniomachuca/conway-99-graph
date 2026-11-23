import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3949 : search 171 [2015584, 2126954, 5935034] 5 1843 6 16 5 9 [6, 14, 10] = [] := by
  decide +kernel
