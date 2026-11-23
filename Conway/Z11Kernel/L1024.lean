import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1024 : search 177 [345264, 345244] 6 25934 5 13 5 9 [2, 2] = [] := by
  decide +kernel
