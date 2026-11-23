import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1215 : search 179 [345264, 3696244] 4 1088 6 4 5 9 [6, 11] = [] := by
  decide +kernel
