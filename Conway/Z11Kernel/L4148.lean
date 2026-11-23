import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4148 : search 174 [2015584, 2353754] 9 2349002 2 8 5 9 [2, 2] = [] := by
  decide +kernel
