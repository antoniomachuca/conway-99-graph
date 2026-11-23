import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6310 : search 174 [2015584, 5618594] 9 763778 1 1 5 9 [1, 3] = [] := by
  decide +kernel
