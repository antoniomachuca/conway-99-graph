import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7408 : search 178 [2015584, 5390714] 5 6698 6 4 5 9 [6, 10] = [] := by
  decide +kernel
