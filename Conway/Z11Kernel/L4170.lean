import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4170 : search 180 [2015584, 2353754] 3 74 10 24 5 9 [8, 18] = [] := by
  decide +kernel
