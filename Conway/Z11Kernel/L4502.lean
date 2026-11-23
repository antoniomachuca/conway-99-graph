import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4502 : search 177 [2015584, 7381154] 6 35426 3 1 5 9 [3, 7] = [] := by
  decide +kernel
