import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2673 : search 176 [2015584, 6027914] 7 27866 3 3 5 9 [3, 9] = [] := by
  decide +kernel
