import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2255 : search 178 [336194, 3470944] 5 2888 6 18 5 9 [4, 6] = [] := by
  decide +kernel
