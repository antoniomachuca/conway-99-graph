import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4097 : search 175 [2015584, 3753434] 8 389450 4 12 5 9 [4, 6] = [] := by
  decide +kernel
