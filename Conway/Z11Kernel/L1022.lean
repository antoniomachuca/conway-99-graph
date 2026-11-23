import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1022 : search 177 [345264, 345244] 6 10382 7 21 5 9 [6, 6] = [] := by
  decide +kernel
