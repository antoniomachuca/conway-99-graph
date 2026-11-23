import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7111 : search 176 [2015584, 4075274] 7 114266 3 5 5 9 [3, 5] = [] := by
  decide +kernel
