import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6761 : search 174 [2015584, 3745874] 9 2636498 1 3 5 9 [1, 2] = [] := by
  decide +kernel
