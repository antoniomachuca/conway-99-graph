import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4392 : search 174 [2015584, 4316114] 9 2066258 1 3 5 9 [1, 2] = [] := by
  decide +kernel
