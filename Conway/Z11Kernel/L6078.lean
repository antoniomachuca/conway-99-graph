import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6078 : search 178 [2015584, 2320274] 5 5618 6 10 5 9 [6, 6] = [] := by
  decide +kernel
