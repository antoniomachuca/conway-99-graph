import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3614 : search 176 [2015584, 2366714] 7 143210 4 8 5 9 [4, 5] = [] := by
  decide +kernel
