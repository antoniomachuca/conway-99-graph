import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6453 : search 174 [2015584, 952994] 9 5429378 1 7 5 9 [1, 0] = [] := by
  decide +kernel
