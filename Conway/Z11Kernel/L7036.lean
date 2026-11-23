import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7036 : search 178 [2015584, 4308554] 5 1514 10 28 5 9 [10, 15] = [] := by
  decide +kernel
