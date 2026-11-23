import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4044 : search 176 [2015584, 3986714] 7 62858 6 16 5 9 [6, 10] = [] := by
  decide +kernel
