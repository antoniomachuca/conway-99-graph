import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7161 : search 171 [2015584, 4036394, 4025594] 5 2647 7 19 5 9 [7, 17, 11] = [] := by
  decide +kernel
