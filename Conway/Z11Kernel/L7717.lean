import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7717 : search 175 [2015584, 5617514] 8 204986 3 5 5 9 [3, 7] = [] := by
  decide +kernel
