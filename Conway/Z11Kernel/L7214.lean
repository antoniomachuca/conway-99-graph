import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7214 : search 174 [2015584, 5935034] 9 447338 1 1 5 9 [1, 3] = [] := by
  decide +kernel
