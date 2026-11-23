import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4145 : search 175 [2015584, 2353754] 8 389450 4 12 5 9 [4, 5] = [] := by
  decide +kernel
