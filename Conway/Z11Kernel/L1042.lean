import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1042 : search 179 [345264, 345244] 4 662 7 17 5 9 [6, 6] = [] := by
  decide +kernel
