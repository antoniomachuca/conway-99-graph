import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6869 : search 177 [2015584, 3706994] 6 31538 6 10 5 9 [6, 6] = [] := by
  decide +kernel
