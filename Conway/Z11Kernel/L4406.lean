import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4406 : search 177 [2015584, 4316114] 6 28946 3 1 5 9 [3, 5] = [] := by
  decide +kernel
