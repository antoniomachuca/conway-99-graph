import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6774 : search 177 [2015584, 3745874] 6 31538 6 10 5 9 [6, 10] = [] := by
  decide +kernel
