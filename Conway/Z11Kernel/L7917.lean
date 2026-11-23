import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7917 : search 175 [2015584, 3517994] 8 344954 5 19 5 9 [5, 4] = [] := by
  decide +kernel
