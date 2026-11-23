import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4013 : search 178 [2015584, 4025594] 5 4538 6 12 5 9 [6, 3] = [] := by
  decide +kernel
