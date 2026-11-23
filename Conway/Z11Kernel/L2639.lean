import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2639 : search 185 [2015584] 6 34994 5 5 5 9 [5] = [] := by
  decide +kernel
