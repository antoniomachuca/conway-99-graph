import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6374 : search 179 [2015584, 4218914] 4 866 8 14 5 9 [8, 10] = [] := by
  decide +kernel
