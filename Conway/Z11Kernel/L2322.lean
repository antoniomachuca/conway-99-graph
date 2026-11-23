import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2322 : search 177 [336194, 5374984] 6 26000 4 10 5 9 [3, 6] = [] := by
  decide +kernel
