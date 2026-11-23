import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4051 : search 174 [2015584, 3986714] 9 2395658 1 3 5 9 [1, 2] = [] := by
  decide +kernel
