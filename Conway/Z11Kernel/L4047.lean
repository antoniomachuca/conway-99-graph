import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4047 : search 175 [2015584, 3986714] 8 156170 4 8 5 9 [4, 8] = [] := by
  decide +kernel
