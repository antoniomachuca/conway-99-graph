import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2433 : search 182 [2015584] 9 717986 3 9 5 9 [3] = [] := by
  decide +kernel
