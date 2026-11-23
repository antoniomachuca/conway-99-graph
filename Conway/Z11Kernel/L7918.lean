import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7918 : search 175 [2015584, 3517994] 8 624890 4 16 5 9 [4, 4] = [] := by
  decide +kernel
