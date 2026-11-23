import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5536 : search 176 [2015584, 7063634] 7 205202 2 2 5 9 [2, 2] = [] := by
  decide +kernel
