import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2817 : search 177 [2015584, 4122794] 6 27866 3 3 5 9 [3, 6] = [] := by
  decide +kernel
