import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8065 : search 175 [2015584, 3479114] 8 943706 3 11 5 9 [3, 4] = [] := by
  decide +kernel
