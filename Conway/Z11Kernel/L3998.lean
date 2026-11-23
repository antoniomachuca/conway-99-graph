import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3998 : search 174 [2015584, 4025594] 9 2356778 1 3 5 9 [1, 2] = [] := by
  decide +kernel
