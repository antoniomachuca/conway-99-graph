import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3953 : search 172 [2015584, 2126954, 5935034] 4 979 5 3 5 9 [5, 15, 5] = [] := by
  decide +kernel
