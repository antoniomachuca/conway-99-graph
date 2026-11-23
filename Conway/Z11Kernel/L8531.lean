import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8531 : search 176 [2015584, 2034074] 7 195914 5 11 5 9 [5, 5] = [] := by
  decide +kernel
