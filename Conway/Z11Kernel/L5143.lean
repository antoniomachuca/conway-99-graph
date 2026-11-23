import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5143 : search 177 [2015584, 4342034] 6 18578 6 18 5 9 [6, 10] = [] := by
  decide +kernel
