import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2280 : search 177 [336194, 3697744] 6 8072 7 21 5 9 [5, 9] = [] := by
  decide +kernel
