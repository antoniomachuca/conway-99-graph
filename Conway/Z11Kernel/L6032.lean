import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6032 : search 177 [2015584, 3719954] 6 18578 6 18 5 9 [6, 2] = [] := by
  decide +kernel
