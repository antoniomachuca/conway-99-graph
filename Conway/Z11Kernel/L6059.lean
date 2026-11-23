import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6059 : search 176 [2015584, 2320274] 7 49682 7 21 5 9 [7, 9] = [] := by
  decide +kernel
